import Feasibility.SurvivorBoxes
import Feasibility.BlockQuantile
import Feasibility.BlockBox

/-!
# Brunn–Minkowski by matched cuts

Bisect a long edge in one box. Cut the other body in the same volume
ratio by a parallel hyperplane. The weighted sum lies on the corresponding
side of the interpolated cut. Zero-mass children require no recursive call.
The sum of all edge lengths decreases by at least ε/2 on either branch.
-/

noncomputable section
namespace Feasibility.Survivors.Dissection
open MeasureTheory Real Set

variable {d : ℕ} {ε a b : ℝ} {A B : Piece d} {C : Set (Space d)}
  {i : Fin d} {s t : ℝ}

def left (A : Piece d) (i : Fin d) (s : ℝ) (hs : s ∈ Icc (A.lo i) (A.hi i)) : Piece d where
  body := low A.body i s
  compact := compact_low A.compact _ _
  lo := A.lo
  hi := Function.update A.hi i s
  valid := by
    intro j
    by_cases hj : j = i
    · subst j; simpa using hs.1
    · rw [Function.update_of_ne hj]; exact A.valid j
  inside := by
    rintro x ⟨hx,he⟩
    refine ⟨(A.inside hx).1,fun j => ?_⟩
    by_cases hj : j = i
    · subst j; rw [Function.update_self]; exact he
    · rw [Function.update_of_ne hj]; exact (A.inside hx).2 j

def right (A : Piece d) (i : Fin d) (s : ℝ) (hs : s ∈ Icc (A.lo i) (A.hi i)) : Piece d where
  body := high A.body i s
  compact := compact_high A.compact _ _
  lo := Function.update A.lo i s
  hi := A.hi
  valid := by
    intro j
    by_cases hj : j = i
    · subst j; simpa using hs.2
    · rw [Function.update_of_ne hj]; exact A.valid j
  inside := by
    rintro x ⟨hx,he⟩
    refine ⟨fun j => ?_,(A.inside hx).2⟩
    by_cases hj : j = i
    · subst j; rw [Function.update_self]; exact he
    · rw [Function.update_of_ne hj]; exact (A.inside hx).1 j

variable (hs : s ∈ Icc (A.lo i) (A.hi i)) (ht : t ∈ Icc (B.lo i) (B.hi i))

theorem left_width : width (left A i s hs) = width A - (A.hi i - s) := by
  rw [change_edge A _ i (by intro j h; simp [left,h])]
  simp only [left, Function.update_self]
  ring

theorem right_width : width (right A i s hs) = width A - (s - A.lo i) := by
  rw [change_edge A _ i (by intro j h; simp [right,h])]
  simp only [right, Function.update_self]
  ring

theorem left_point {x : Space d} (hx : x ∈ Icc (left A i s hs).lo (left A i s hs).hi) :
    x ∈ Icc A.lo A.hi ∧ x i ≤ s := by
  have h : x i ≤ s := by simpa [left] using hx.2 i
  refine ⟨⟨hx.1,fun j => ?_⟩,h⟩
  by_cases he : j = i
  · subst j; exact h.trans hs.2
  · simpa [left,he] using hx.2 j

theorem right_point {x : Space d} (hx : x ∈ Icc (right A i s hs).lo (right A i s hs).hi) :
    x ∈ Icc A.lo A.hi ∧ s ≤ x i := by
  have h : s ≤ x i := by simpa [right] using hx.1 i
  refine ⟨⟨fun j => ?_,hx.2⟩,h⟩
  by_cases he : j = i
  · subst j; exact hs.1.trans h
  · simpa [right,he] using hx.1 j

theorem holds_left (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Holds ε a b A B C) :
    Holds ε a b (left A i s hs) (left B i t ht) (low C i (a*s+b*t)) := by
  rintro x hx y hy ⟨u,hu,hxu⟩ ⟨v,hv,hyv⟩
  obtain ⟨hx',hs'⟩ := left_point hs hx
  obtain ⟨hy',ht'⟩ := left_point ht hy
  exact ⟨h x hx' y hy' ⟨u,hu.1,hxu⟩ ⟨v,hv.1,hyv⟩,
    add_le_add (mul_le_mul_of_nonneg_left hs' ha) (mul_le_mul_of_nonneg_left ht' hb)⟩

theorem holds_right (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Holds ε a b A B C) :
    Holds ε a b (right A i s hs) (right B i t ht) (high C i (a*s+b*t)) := by
  rintro x hx y hy ⟨u,hu,hxu⟩ ⟨v,hv,hyv⟩
  obtain ⟨hx',hs'⟩ := right_point hs hx
  obtain ⟨hy',ht'⟩ := right_point ht hy
  exact ⟨h x hx' y hy' ⟨u,hu.1,hxu⟩ ⟨v,hv.1,hyv⟩,
    add_le_add (mul_le_mul_of_nonneg_left hs' ha) (mul_le_mul_of_nonneg_left ht' hb)⟩

theorem bisect {k : ℕ} (ih : Claim d ε k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hw : width A + width B ≤ ((k:ℝ)+1)*(ε/2)) (hk : IsCompact C)
    (h : Holds ε a b A B C) (hA : 0 < volume.real A.body) (hB : 0 < volume.real B.body)
    (hi : ε < A.hi i - A.lo i) :
    volume.real A.body ^ a * volume.real B.body ^ b ≤ volume.real C := by
  let s := (A.lo i + A.hi i)/2
  have hs : s ∈ Icc (A.lo i) (A.hi i) := by
    unfold s
    constructor <;> linarith only [A.valid i]
  let q := volume.real (low A.body i s) / volume.real A.body
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨div_nonneg measureReal_nonneg hA.le,
    (div_le_one hA).mpr (measureReal_mono inter_subset_left A.compact.measure_lt_top.ne)⟩
  have hqA : volume.real (low A.body i s) = q * volume.real A.body :=
    (div_mul_cancel₀ _ hA.ne').symm
  obtain ⟨t,ht,hqB⟩ := quantile B.compact i (B.valid i)
    (fun x hx => ⟨(B.inside hx).1 i,(B.inside hx).2 i⟩) hq
  have hleft : width (left A i s hs) + width (left B i t ht) ≤ k*(ε/2) := by
    rw [left_width hs,left_width ht]
    unfold s
    linarith only [hw,ht.2,hi]
  have hright : width (right A i s hs) + width (right B i t ht) ≤ k*(ε/2) := by
    rw [right_width hs,right_width ht]
    unfold s
    linarith only [hw,ht.1,hi]
  have hqA' : volume.real (high A.body i s) = (1-q) * volume.real A.body := by
    linarith only [split_volume A.compact i s,hqA]
  have hqB' : volume.real (high B.body i t) = (1-q) * volume.real B.body := by
    linarith only [split_volume B.compact i t,hqB]
  have lo := ih.scaled (A := left A i s hs) (B := left B i t ht)
    ha hb hab hq.1 hA hB hqA hqB hleft (compact_low hk _ _) (holds_left hs ht ha hb h)
  have up := ih.scaled (A := right A i s hs) (B := right B i t ht)
    ha hb hab (sub_nonneg.mpr hq.2) hA hB hqA' hqB' hright (compact_high hk _ _)
    (holds_right hs ht ha hb h)
  linarith only [lo,up,split_volume hk i (a*s+b*t)]

theorem small_boxes (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hk : IsCompact C) (h : Holds ε a b A B C)
    (hA : 0 < volume.real A.body) (hB : 0 < volume.real B.body)
    (hA' : ∀ i, A.hi i - A.lo i ≤ ε) (hB' : ∀ i, B.hi i - B.lo i ≤ ε) :
    volume.real A.body ^ a * volume.real B.body ^ b ≤ volume.real C := by
  obtain ⟨u,hu⟩ := nonempty_of_measureReal_ne_zero hA.ne'
  obtain ⟨v,hv⟩ := nonempty_of_measureReal_ne_zero hB.ne'
  refine le_trans ?_ (mix_box ha hb hab A.valid B.valid hk (fun x hx y hy =>
    h x hx y hy ⟨u,hu,near_box hε.le hA' hx hu⟩ ⟨v,hv,near_box hε.le hB' hy hv⟩))
  exact mul_le_mul (rpow_le_rpow hA.le (measureReal_mono A.inside isCompact_Icc.measure_lt_top.ne) ha)
    (rpow_le_rpow hB.le (measureReal_mono B.inside isCompact_Icc.measure_lt_top.ne) hb)
    (rpow_nonneg hB.le _) (rpow_nonneg measureReal_nonneg _)

theorem subdivide (d : ℕ) (ε : ℝ) (hε : 0 < ε) (k : ℕ) : Claim d ε k := by
  induction k with
  | zero =>
    intro a b ha hb hab A B C hw hk h hA hB
    rw [Nat.cast_zero,zero_mul] at hw
    exact small_boxes hε ha hb hab hk h hA hB
      (fun j => by linarith only [width_le A j,hw,width_nonneg B,hε])
      (fun j => by linarith only [width_le B j,hw,width_nonneg A,hε])
  | succ k ih =>
    intro a b ha hb hab A B C hw hk h hA hB
    rw [Nat.cast_succ] at hw
    by_cases h1 : ∀ i, A.hi i - A.lo i ≤ ε
    · by_cases h2 : ∀ i, B.hi i - B.lo i ≤ ε
      · exact small_boxes hε ha hb hab hk h hA hB h1 h2
      · push_neg at h2
        obtain ⟨j,hj⟩ := h2
        rw [mul_comm]
        exact bisect ih hb ha (by linarith) (by rwa [add_comm (width B)])
          hk h.flip hB hA hj
    · push_neg at h1
      obtain ⟨j,hj⟩ := h1
      exact bisect ih ha hb hab hw hk h hA hB hj

end Feasibility.Survivors.Dissection
