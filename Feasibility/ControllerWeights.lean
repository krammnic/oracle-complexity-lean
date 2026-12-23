import Feasibility.ControllerOnline

/-!
# The actual stored weights need no transcendental operations

Each input weight is the reciprocal of a squared slack. The test for
inheriting a parent's weight is a pair of multiplicative comparisons.
The work of a launch uses its completed parent, not a fresh evaluation
of the parent history.
-/
noncomputable section
namespace Feasibility.Schedule.Trace
open Finset

variable {D : ℝ} (T : Trace D)

def within (j : ℕ) (x y : ℝ) : Prop := y ≤ factor j * x ∧ x ≤ factor j * y
instance (j : ℕ) (x y : ℝ) : Decidable (within j x y) := by unfold within; infer_instance

def chooseWeight (j : ℕ) (I : Finset ℕ) (x y : ℕ → ℝ) (i : ℕ) :=
  if i ∈ I ∧ within j (x i) (y i) then y i else x i

def stored (w : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, t => w t
  | r+1, j, t =>
    let p := parent t (2^j)
    chooseWeight j (T.active p) (w t) (stored w r (j+1) p)

variable {w : ℕ → ℕ → ℝ}

theorem stored_eq (hw : ∀ t i, i ∈ T.active t → w t i = Real.exp (T.u t i))
    (r j t i : ℕ) (hi : i ∈ T.active t) :
    T.stored w r j t i = Real.exp (T.estimate r j t i) := by
  induction r generalizing j t with
  | zero => exact hw t i hi
  | succ r ih =>
    simp only [stored, chooseWeight, estimate, hw _ _ hi, weight_test]
    by_cases hp : i ∈ T.active (parent t (2^j))
    · rw [ih (j+1) _ hp]
      simp only [within, apply_ite Real.exp]
    · simp [hp]

def changedWeights (w : ℕ → ℕ → ℝ) (r j t : ℕ) : Finset ℕ :=
  let p := parent t (2^j)
  (T.active p ∩ T.active t).filter fun i =>
    ¬ within j (w t i) (T.stored w r (j+1) p i)

theorem changedWeights_eq (hw : ∀ t i, i ∈ T.active t → w t i = Real.exp (T.u t i))
    (r j t : ℕ) :
    T.changedWeights w r j t = (T.job r j t).changed j := by
  have hp : parent t (2^j) ≤ t := by
    rcases (parent_spec t (2^j) (by positivity)).2.1 with h|h <;> omega
  unfold changedWeights Job.changed Job.age job
  simp only [Nat.add_sub_of_le hp]
  apply filter_congr
  intro i hi
  obtain ⟨hi',hi''⟩ := mem_inter.mp hi
  rw [hw _ _ hi'', T.stored_eq hw _ _ _ _ hi', ← not_le, weight_test]
  rfl

def rawRank (w : ℕ → ℕ → ℝ) (r j t : ℕ) :=
  (symmDiff (T.active (parent t (2^j))) (T.active t)).card +
    2 * (T.changedWeights w r j t).card

theorem rawRank_eq (hw : ∀ t i, i ∈ T.active t → w t i = Real.exp (T.u t i))
    (r j t : ℕ) : T.rawRank w r j t = (T.job r j t).rank j := by
  rw [rawRank, T.changedWeights_eq hw]
  rfl

/-- Verification can also use an input sequence known only up to time n.
Any values after n are immaterial for the prefix. -/
theorem stored_prefix {n t : ℕ}
    (hw : ∀ t ≤ n, ∀ i ∈ T.active t, w t i = Real.exp (T.u t i))
    (r j i : ℕ) (ht : t ≤ n) (hi : i ∈ T.active t) :
    T.stored w r j t i = Real.exp (T.estimate r j t i) := by
  induction r generalizing j t with
  | zero => exact hw t ht i hi
  | succ r ih =>
    have hp : parent t (2^j) ≤ t := by
      rcases (parent_spec t (2^j) (by positivity)).2.1 with h|h <;> omega
    simp only [stored, chooseWeight, estimate, hw _ ht _ hi, weight_test]
    by_cases hm : i ∈ T.active (parent t (2^j))
    · rw [ih (j+1) (hp.trans ht) hm]
      simp only [within, apply_ite Real.exp]
    · simp [hm]

end Feasibility.Schedule.Trace

namespace Feasibility.Edits.Controller
open Matrix Endpoint

variable {d : Type*} [Fintype d] [DecidableEq d] {l : d → ℝ} {U A : ℝ}
    {J n : ℕ} {B C : Board l A} {W : Tape d}

/-- Every original weight in a real prefix comes from a positive slack
using just two arithmetic operations. -/
theorem Scheduled.input (hs : Scheduled U J B W n C) {t : ℕ} (ht : t ≤ n)
    {i : ℕ} (hi : i ∈ W.H.active t) :
    ∃ s : ℝ, 0 < s ∧ W.H.u t i = -2 * Real.log s ∧ Real.exp (W.H.u t i) = 1/s^2 := by
  induction hs with
  | initial =>
    have he : t = 0 := Nat.eq_zero_of_le_zero ht
    simp [he, W.H.empty] at hi
  | @next n C ι _ S T N p prior e ch ref fit result hc space ih =>
    rcases ht.eq_or_lt with he|hlt
    · subst t
      obtain ⟨a,_,hu⟩ := fit
      obtain ⟨j,hj⟩ := a.surjective ⟨i,hi⟩
      have h := hu j
      rw [hj] at h
      change W.H.u (n+1) i = -2 * Real.log (S.s j) at h
      exact ⟨S.s j, S.slack j, h, by rw [h, Schedule.Trace.exp_log_weight (S.slack j)]⟩
    · exact ih (Nat.le_of_lt_succ hlt)

end Feasibility.Edits.Controller
