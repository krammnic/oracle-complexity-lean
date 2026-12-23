import Feasibility.Averaging
import Mathlib.Data.Prod.Lex

/-!
A query lower bound by pairing neighbouring inputs. Each call may be
charged to one bit. If neither endpoint of a hypercube edge charges that
bit, the two computations receive an identical rejection. This works
for arbitrary adaptive policies, without a prior bound on their depth.
-/
noncomputable section
namespace Feasibility.Edges
open Finset MeasureTheory Disclosure.Tree
variable {I X : Type*}

abbrev World (I : Type*) := I → Bool

open scoped Classical in
def toggle (i : I) (w : World I) : World I :=
  fun j => if j = i then !(w j) else w j

@[simp] theorem twice (i : I) (w : World I) : toggle i (toggle i w) = w := by
  ext j
  by_cases h : j = i <;> simp [toggle, h]

def swapBit (i : I) : Equiv.Perm (World I) :=
  ⟨toggle i, toggle i, twice i, twice i⟩

/-- A strategy can use every previous reply and the entire random tape.
The value 'none' of the oracle is a successful membership test. An output
point can be tested by one extra call. Histories are newest first. -/
abbrev Policy (X : Type*) := List X → X

def hit (o : X → Option X) (p : Policy X) (h : List X) : ℕ → Prop
  | 0 => False
  | k+1 => match o (p h) with
    | none => True
    | some a => hit o p (a :: h) k

/-- A proof-only accounting function. Charges are never shown to the policy. -/
def bill [DecidableEq I] (o : X → Option X) (c : X → Option I) (p : Policy X)
    (h : List X) (i : I) : ℕ → ℝ
  | 0 => 0
  | k+1 => (if c (p h) = some i then 1 else 0) +
      match o (p h) with
      | none => 0
      | some a => bill o c p (a :: h) i k

variable [DecidableEq I]
theorem bill_nonneg (o : X → Option X) (c : X → Option I) (p : Policy X)
    (h : List X) (i : I) (k : ℕ) : 0 ≤ bill o c p h i k := by
  induction k generalizing h with
  | zero => simp [bill]
  | succ k ih =>
    rw [bill]
    exact add_nonneg (by split <;> norm_num) (by split; exact le_rfl; apply ih)

theorem bill_sum [Fintype I] (o : X → Option X) (c : X → Option I) (p : Policy X)
    (h : List X) (k : ℕ) : (∑ i, bill o c p h i k) ≤ k := by
  induction k generalizing h with
  | zero => simp [bill]
  | succ k ih =>
    simp only [bill, sum_add_distrib, Nat.cast_succ]
    have hb : (∑ i : I, if c (p h) = some i then (1:ℝ) else 0) ≤ 1 := by
      cases c (p h) <;> simp
    rw [add_comm (k:ℝ)]
    refine add_le_add hb ?_
    cases o (p h) with
    | none => simp
    | some a => exact ih _

/-- If both runs hit their targets, one of them must pay for this edge. -/
theorem pay {o o' : X → Option X} {c c' : X → Option I} {i : I}
    (shared : ∀ x, c x ≠ some i → c' x ≠ some i →
      ∃ a, o x = some a ∧ o' x = some a)
    (p : Policy X) (h : List X) (k l : ℕ) (u : hit o p h k) (v : hit o' p h l) :
    1 ≤ bill o c p h i k + bill o' c' p h i l := by
  induction k generalizing h l with
  | zero => simp [hit] at u
  | succ k ih =>
    cases l with
    | zero => simp [hit] at v
    | succ l =>
      have single (f : X → Option X) (g : X → Option I) (t : ℕ)
          (hg : g (p h) = some i) : 1 ≤ bill f g p h i (t+1) := by
        rw [bill, if_pos hg]
        apply le_add_of_nonneg_right
        split
        · exact le_rfl
        · apply bill_nonneg
      by_cases hc : c (p h) = some i
      · exact le_add_of_le_of_nonneg (single o c k hc) (bill_nonneg _ _ _ _ _ _)
      by_cases hd : c' (p h) = some i
      · exact le_add_of_nonneg_of_le (bill_nonneg _ _ _ _ _ _) (single o' c' l hd)
      obtain ⟨a, ha, hb⟩ := shared (p h) hc hd
      simp only [hit, ha, hb] at u v
      simpa only [bill, hc, hd, if_false, zero_add, ha, hb] using ih (a :: h) l u v

variable [Fintype I]

structure Charging (o : World I → X → Option X) (c : World I → X → Option I) : Prop where
  shared : ∀ w i x, c w x ≠ some i → c (toggle i w) x ≠ some i →
    ∃ a, o w x = some a ∧ o (toggle i w) x = some a

/-- Sum over the directed edges of the Boolean cube, once for a fixed tape. -/
theorem count {o : World I → X → Option X} {c : World I → X → Option I}
    (H : Charging o c) (p : Policy X) (t : World I → ℕ) (s : World I → ℝ)
    (hs : ∀ w, s w ≤ 1) (ok : ∀ w, 0 < s w → hit (o w) p [] (t w)) :
    2 * (∑ w, s w) * Fintype.card I ≤
      (Fintype.card (World I) : ℝ) * Fintype.card I + 2 * ∑ w, (t w : ℝ) := by
  let b := fun (w : World I) (i : I) => bill (o w) (c w) p [] i (t w)
  have he (i : I) (w : World I) :
      s w + s (swapBit i w) ≤ 1 + (b w i + b (swapBit i w) i) := by
    have hu : 0 ≤ b w i := bill_nonneg _ _ _ _ _ _
    have hv : 0 ≤ b (swapBit i w) i := bill_nonneg _ _ _ _ _ _
    by_cases hw : 0 < s w
    · by_cases hw' : 0 < s (swapBit i w)
      · have hp : 1 ≤ b w i + b (swapBit i w) i :=
          pay (H.shared w i) p [] _ _ (ok w hw) (ok _ hw')
        linarith [hs w, hs (swapBit i w)]
      · linarith [hs w]
    · linarith [hs (swapBit i w)]
  have he' (i : I) : 2 * (∑ w, s w) ≤
      (Fintype.card (World I) : ℝ) + 2 * ∑ w, b w i := by
    have h := sum_le_sum (s := univ) (fun w _ => he i w)
    simp only [sum_add_distrib, Equiv.sum_comp (swapBit i) s,
      Equiv.sum_comp (swapBit i) (fun w => b w i), sum_const, card_univ, nsmul_eq_mul] at h
    linarith
  have ha := sum_le_sum (s := univ) (fun i _ => he' i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at ha
  have hcost : (∑ i, ∑ w, b w i) ≤ ∑ w, (t w : ℝ) := by
    rw [sum_comm]
    exact sum_le_sum fun w _ => bill_sum _ _ _ _ _
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A quantitative lower bound with arbitrary input-dependent stopping
times. Only count and success measurability on each input are needed. -/
theorem randomized {o : World I → X → Option X} {c : World I → X → Option I}
    (H : Charging o c) (p : Ω → Policy X) (A : World I → Set Ω)
    (N : World I → Ω → ℕ) (Q : ℝ)
    (hA : ∀ w, MeasurableSet (A w))
    (hN : ∀ w, Integrable (fun ω => (N w ω : ℝ)) μ)
    (hs : ∀ w, 2 / 3 ≤ μ.real (A w))
    (hq : ∀ w, (∫ ω, (N w ω : ℝ) ∂μ) ≤ Q)
    (hu : ∀ w, ∀ᵐ ω ∂μ, ω ∈ A w → hit (o w) (p ω) [] (N w ω + 1)) :
    (Fintype.card I : ℝ) ≤ 6 * (1 + Q) := by
  let B : World I → Ω → ℝ := fun w => (A w).indicator 1
  let C : World I → Ω → ℝ := fun w ω => N w ω
  have hB : ∀ w, Integrable (B w) μ := fun w => (integrable_const _).indicator (hA w)
  have hC : ∀ w, Integrable (C w) μ := hN
  have hlo : 2 / 3 ≤ ∫ ω, inputMean B ω ∂μ := by
    refine le_integral_inputMean hB (fun w => ?_)
    unfold B
    rw [integral_indicator_one (hA w)]
    exact hs w
  have hhi := integral_inputMean_le hC hq
  have hw : 0 < (Fintype.card (World I) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : ∀ᵐ ω ∂μ, inputMean B ω * (2 * Fintype.card I) ≤
      (Fintype.card I : ℝ) + 2 * (inputMean C ω + 1) := by
    filter_upwards [ae_all_iff.mpr hu] with ω ho
    have hh := count H (p ω) (fun w => N w ω + 1) (fun w => B w ω)
      (by intro w; simp [B, Set.indicator]; split <;> norm_num)
      (by
        intro w h
        apply ho w
        by_contra hn
        simp [B, Set.indicator, hn] at h)
    simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul,
      card_univ, mul_one] at hh
    unfold inputMean C
    rw [div_mul_eq_mul_div, div_le_iff₀ hw, add_mul, mul_assoc (2:ℝ), add_mul,
      div_mul_cancel₀ _ hw.ne']
    linarith only [hh]
  have hc := integrable_inputMean hC
  have hi := integral_mono_ae ((integrable_inputMean hB).mul_const _)
    ((integrable_const _).add ((hc.add (integrable_const 1)).const_mul 2)) hp
  simp only [Pi.add_apply] at hi
  have hci : Integrable (fun ω => 2 * (inputMean C ω + 1)) μ :=
    (hc.add (integrable_const 1)).const_mul 2
  rw [integral_mul_const, integral_add (integrable_const _) hci, integral_const_mul,
    integral_add hc (integrable_const 1),
    integral_const, integral_const] at hi
  simp [Measure.real] at hi
  linarith only [hi, hhi, mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α := ℝ)
    (Fintype.card I))]

end Feasibility.Edges
