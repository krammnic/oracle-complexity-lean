import Feasibility.Controller
import Feasibility.CostCenter

/-!
# Persistent identifiers and the actual sequence of metric requests

The identifier of a new row is the number of previously completed edits.
The time-t input stores the slacks immediately *before* recentering. On
surviving rows the next edit leaves those recentered slacks unchanged.
-/
noncomputable section
namespace Feasibility.Edits.Controller
open Matrix Determinant Progress Endpoint Center Finset
open scoped Matrix ComplexOrder

variable {d : Type*} {ι : Type} [Fintype ι] {p n : ℕ}

def ids (a : ι → ℕ) : Finset ℕ := univ.image a

@[simp] theorem mem_ids {a : ι → ℕ} {j : ℕ} : j ∈ ids a ↔ ∃ i, a i = j := by simp [ids]

theorem ids_card {a : ι → ℕ} (ha : Function.Injective a) :
    (ids a).card = Fintype.card ι := by rw [ids, card_image_of_injective _ ha, card_univ]

/-- Labeling the next request, including stability of normals and slacks. -/
structure Labels (a : Fin p → ℕ) (s : Fin p → ℝ) (V : ℕ → d → ℝ) (n : ℕ)
    (N : Matrix ι d ℝ) (u : ι → ℝ) where
  key : ι → ℕ
  vec : ℕ → d → ℝ
  inj : Function.Injective key
  fresh : ∀ i, key i < n+1
  normal : ∀ i, N i = vec (key i)
  old : ∀ j, j < n → vec j = V j
  single : (symmDiff (ids a) (ids key)).card ≤ 1
  retained : ∀ i, key i < n → ∃ j, a j = key i ∧ s j = u i

variable {N : Matrix (Fin p) d ℝ} {s : Fin p → ℝ} {F : Matrix ι d ℝ} {u : ι → ℝ}

def label (ch : Change N s F u) (a : Fin p → ℕ) (V : ℕ → d → ℝ)
    (ha : Function.Injective a) (hb : ∀ i, a i < n) (hv : ∀ i, N i = V (a i)) :
    Labels a s V n F u := by
  cases ch with
  | same e =>
    refine ⟨a ∘ e, V, ha.comp e.injective, fun i => (hb (e i)).trans (Nat.lt_succ_self _),
      fun i => hv (e i), fun _ _ => rfl, ?_, fun i _ => ⟨e i, rfl, rfl⟩⟩
    have h : ids (a ∘ e) = ids a := by
      ext k
      simp only [mem_ids, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩
    simp [h, symmDiff_self]
  | drop i =>
    refine ⟨a ∘ i.succAbove, V, ha.comp Fin.succAbove_right_injective,
      fun j => (hb (i.succAbove j)).trans (Nat.lt_succ_self _),
      fun j => hv (i.succAbove j), fun _ _ => rfl, ?_, fun j _ => ⟨i.succAbove j, rfl, rfl⟩⟩
    apply le_trans (b := ({a i} : Finset ℕ).card) _ (by simp)
    apply card_le_card
    intro k hk
    rw [mem_symmDiff] at hk
    simp only [mem_ids, Function.comp_apply] at hk
    rcases hk with ⟨⟨j, rfl⟩, h⟩ | ⟨⟨j, rfl⟩, h⟩
    · by_cases he : j = i
      · simp [he]
      · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq he
        exact False.elim (h ⟨z, congrArg a hz⟩)
    · exact False.elim (h ⟨i.succAbove j, rfl⟩)
  | append v x =>
    let k := Sum.elim a (fun _ : Unit => n)
    let V' := Function.update V n v
    refine ⟨k, V', ?_, ?_, ?_, fun j hj => Function.update_of_ne hj.ne _ _, ?_, ?_⟩
    · intro i j h
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl (ha h)
        | inr _ => exact False.elim ((hb i).ne h)
      | inr i =>
        cases j with
        | inl j => exact False.elim ((hb j).ne h.symm)
        | inr j => rw [Subsingleton.elim i j]
    · rintro (j|_)
      · exact (hb j).trans (Nat.lt_succ_self _)
      · exact Nat.lt_succ_self _
    · rintro (j|_)
      · exact (hv j).trans (Function.update_of_ne (hb j).ne _ _).symm
      · exact (Function.update_self n v V).symm
    · apply le_trans (b := ({n} : Finset ℕ).card) _ (by simp)
      apply card_le_card
      intro i hi
      rw [mem_symmDiff] at hi
      simp only [mem_ids] at hi
      rcases hi with ⟨⟨j, rfl⟩, h⟩ | ⟨⟨j, rfl⟩, h⟩
      · exact False.elim (h ⟨.inl j, rfl⟩)
      · cases j with
        | inl j => exact False.elim (h ⟨j, rfl⟩)
        | inr _ => exact mem_singleton_self _
    · rintro (j|_) h
      · exact ⟨j, rfl, rfl⟩
      · exact False.elim ((lt_irrefl n) h)

def weights (k : ι → ℕ) (u : ι → ℝ) : ℕ → ℝ :=
  Function.extend k (fun i => -2 * Real.log (u i)) 0

omit [Fintype ι] in
theorem weights_apply {k : ι → ℕ} (hk : Function.Injective k) (i : ι) :
    weights k u (k i) = -2 * Real.log (u i) := hk.extend_apply _ _ _

variable {a : Fin p → ℕ} {V : ℕ → d → ℝ}

/-- A single recentering drift pays for the transition to the next request. -/
theorem Labels.movement (L : Labels a s V n F u) (z : ℕ → ℝ)
    (ha : Function.Injective a) (hb : ∀ i, a i < n)
    (h : ∑ i, (-2 * Real.log (s i) - z (a i))^2 ≤ (1:ℝ)^2) :
    ∑ j ∈ ids a ∩ ids L.key, (weights L.key u j - z j)^2 ≤ (1:ℝ)^2 := by
  let w := weights a s
  calc
    _ = ∑ j ∈ ids a ∩ ids L.key, (w j - z j)^2 := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨h1, h2⟩ := mem_inter.mp hj
      obtain ⟨i, rfl⟩ := mem_ids.mp h2
      obtain ⟨r, hr⟩ := mem_ids.mp h1
      obtain ⟨k, hk, hs⟩ := L.retained i (hr ▸ hb r)
      have hw : w (L.key i) = -2 * Real.log (u i) := by
        rw [← hk, ← hs]
        exact weights_apply ha _
      rw [hw, weights_apply L.inj]
    _ ≤ ∑ j ∈ ids a, (w j - z j)^2 :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [ids, sum_image ha.injOn]
      simpa only [w, weights_apply ha] using h

end Feasibility.Edits.Controller

namespace Feasibility.Edits.Controller
open Matrix Determinant Progress Endpoint Center Finset Schedule
open scoped Matrix ComplexOrder

variable {d : Type*} {ι : Type} [Fintype ι] {p n : ℕ}

structure Tape (d : Type*) [Fintype d] where
  H : Schedule.Trace 1
  V : ℕ → d → ℝ
  born : ∀ t, ∀ j ∈ H.active t, j < t
  space : ∀ t, ((H.active t).card : ℝ) * β ≤ Fintype.card d + β

variable [Fintype d]

namespace Tape

def blank (d : Type*) [Fintype d] : Tape d where
  H := ⟨fun _ => ∅, fun _ => 0, rfl, by simp, by simp, by simp⟩
  V := 0
  born := by simp
  space := by
    have hb : 0 < β := by norm_num [β,w,c]
    intro t
    simp only [card_empty, Nat.cast_zero, zero_mul]
    positivity

/-- Repeated last input after time n allows a finite prefix to be supplied
to the infinite scheduling API. -/
def push (T : Tape d) (n : ℕ) (I : Finset ℕ) (z : ℕ → ℝ) (V : ℕ → d → ℝ)
    (early : ∀ i ∈ I, i < n+1) (size : (I.card : ℝ) * β ≤ Fintype.card d + β)
    (one : (symmDiff (T.H.active n) I).card ≤ 1)
    (old : ∀ i ∈ I, i < n → i ∈ T.H.active n)
    (move : ∑ i ∈ T.H.active n ∩ I, (z i - T.H.u n i)^2 ≤ (1:ℝ)^2) : Tape d where
  H := {
    active := fun t => if t ≤ n then T.H.active t else I
    u := fun t => if t ≤ n then T.H.u t else z
    empty := by simp [T.H.empty]
    single := by
      intro t
      rcases lt_trichotomy t n with h|rfl|h
      · simpa only [if_pos h.le, if_pos (Nat.succ_le_of_lt h)] using T.H.single t
      · simpa using one
      · simp [not_le_of_gt h, show ¬t+1 ≤ n by omega]
    interval := by
      intro s p t i hsp hpt his hit
      by_cases hp : p ≤ n
      · rw [if_pos (hsp.trans hp)] at his
        rw [if_pos hp]
        by_cases ht : t ≤ n
        · rw [if_pos ht] at hit
          exact T.H.interval hsp hpt his hit
        · rw [if_neg ht] at hit
          exact T.H.interval hsp hp his
            (old i hit ((T.born s i his).trans_le (hsp.trans hp)))
      · rw [if_neg (show ¬t ≤ n by omega)] at hit
        rw [if_neg hp]
        exact hit
    step := by
      intro t
      rcases lt_trichotomy t n with h|rfl|h
      · simpa only [if_pos h.le, if_pos (Nat.succ_le_of_lt h)] using T.H.step t
      · simpa using move
      · simp [not_le_of_gt h, show ¬t+1 ≤ n by omega] }
  V := V
  born := by
    intro t i hi
    change i ∈ (if t ≤ n then T.H.active t else I) at hi
    split at hi
    · exact T.born _ _ hi
    · exact (early i hi).trans_le (by omega)
  space := by
    intro t
    by_cases ht : t ≤ n
    · simpa only [if_pos ht] using T.space t
    · simpa only [if_neg ht] using size

structure Preserves (T W : Tape d) (n : ℕ) : Prop where
  sets : ∀ t ≤ n, W.H.active t = T.H.active t
  weights : ∀ t ≤ n, W.H.u t = T.H.u t
  vectors : ∀ i < n, W.V i = T.V i

variable {T W : Tape d}

theorem Preserves.estimate (h : T.Preserves W n) (r j t : ℕ) (ht : t ≤ n) :
    W.H.estimate r j t = T.H.estimate r j t := by
  induction r generalizing j t with
  | zero => exact h.weights _ ht
  | succ r ih =>
    have hp : parent t (2^j) ≤ t := by
      rcases (parent_spec t (2^j) (by positivity)).2.1 with h|h <;> omega
    funext i
    simp only [Schedule.Trace.estimate, h.weights t ht, h.sets _ (hp.trans ht),
      ih (j+1) _ (hp.trans ht)]

variable [DecidableEq d]

def model (T : Tape d) (J t : ℕ) (l z : d → ℝ) (k : ℝ) :=
  T.H.capped T.V J t l z k

/-- Snapshot construction is causal. Future requests leave every model
already used by the recurrence unchanged. -/
theorem Preserves.model (h : T.Preserves W n) (J t : ℕ) (ht : t ≤ n)
    (l z : d → ℝ) (k : ℝ) : W.model J t l z k = T.model J t l z k := by
  unfold Tape.model Schedule.Trace.capped Schedule.Trace.snapshot
  rw [h.sets _ ht, h.estimate J 0 _ ht]
  congr 1
  ext i j
  rw [Schedule.Trace.gram_apply, Schedule.Trace.gram_apply]
  exact congrArg (_ + ·) (sum_congr rfl fun m hm => by rw [h.vectors m
    ((T.born t m hm).trans_le ht)])

end Tape
end Feasibility.Edits.Controller
