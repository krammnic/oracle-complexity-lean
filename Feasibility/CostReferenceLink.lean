import Feasibility.ControllerRows
import Feasibility.CostReference

/-! # Reference-table updates for each controller edit -/

noncomputable section
namespace Feasibility.Edits.Controller
open Matrix Determinant Endpoint
open scoped Matrix

variable {d : Type*} {ι : Type} {p : ℕ}

/-- The matrices are the rows scaled by the *reference* slacks. A
correction or deletion puts the distinguished row in the final slot. -/
inductive RefEdit : {p : ℕ} → Matrix (Fin p) d ℝ → {ι : Type} → Matrix ι d ℝ → Type _ where
  | same {p : ℕ} {P : Matrix (Fin p) d ℝ} {ι : Type}
      (e : ι ≃ Fin p) : RefEdit P (reRows e P)
  | append {p : ℕ} {P : Matrix (Fin p) d ℝ} (a : d → ℝ) : RefEdit P (attach P a)
  | drop {p : ℕ} {P : Matrix (Fin (p+1)) d ℝ} (i : Fin (p+1)) : RefEdit P (kept P i)
  | correct {p : ℕ} {P : Matrix (Fin (p+1)) d ℝ} (i : Fin (p+1)) (a : d → ℝ) :
      RefEdit P (attach (kept P i) a)

namespace RefEdit

variable [Fintype d] {P : Matrix (Fin p) d ℝ} {F : Matrix ι d ℝ}

def apply (R : RefEdit P F) (c : ℝ) (X : Bank.Data d (Fin p)) :
    Schedule.Block.Charged (Bank.Data d ι) :=
  match R with
  | .same e => ⟨Bank.permute e X, 0⟩
  | @RefEdit.append _ _ Q a => Bank.push c Q a X
  | @RefEdit.drop _ _ Q i => Bank.pop c (kept Q i) (Q i) (Bank.permute (expose i) X)
  | @RefEdit.correct _ _ Q i a => Bank.correct c (kept Q i) (Q i) a (Bank.permute (expose i) X)

variable [DecidableEq d] {l : d → ℝ} {c K : ℝ}

/-- The controller uses exactly the reference scores of its new table.
The two-batch allowance also covers the one-batch and no-change cases. -/
theorem cost [Fintype ι] (R : RefEdit P F) (hl : ∀ j, 0 < l j)
    (hd : 0 < Fintype.card d) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hp : (p:ℝ) ≤ K * Fintype.card d) :
    (R.apply c (Bank.data l P)).value = Bank.data l F ∧
    (R.apply c (Bank.data l P)).work ≤ 2 * Bank.budget c K * (Fintype.card d : ℝ)^2 := by
  have hb : 0 ≤ Bank.budget c K * (Fintype.card d : ℝ)^2 := by unfold Bank.budget; positivity
  cases R with
  | same e =>
    refine ⟨Bank.permute_value e _ _, ?_⟩
    change (0:ℝ) ≤ _
    rw [mul_assoc, two_mul]
    exact add_nonneg hb hb
  | @append p P a =>
    rename_i inst
    have he : inst = instFintypeSum (Fin p) Unit := Subsingleton.elim _ _
    subst inst
    have hm : (Fintype.card (Fin p) : ℝ) ≤ K * Fintype.card d := by simpa using hp
    refine ⟨?_, ?_⟩
    · exact Bank.push_value hl c P a
    · rw [mul_assoc, two_mul]
      exact (Bank.push_work hc hd hK hm P a _).trans (le_add_of_nonneg_right hb)
  | @drop p P i =>
    rename_i inst
    have he : inst = Fin.fintype p := Subsingleton.elim _ _
    subst inst
    have hm : (Fintype.card (Fin p) : ℝ) ≤ K * Fintype.card d := by
      simpa only [Fintype.card_fin] using (Nat.cast_le.mpr (Nat.le_succ p)).trans hp
    simp only [apply, Bank.permute_value, expose_rows]
    refine ⟨Bank.pop_value hl c _ _, ?_⟩
    rw [mul_assoc, two_mul]
    exact (Bank.pop_work hc hd hK hm _ _ _).trans (le_add_of_nonneg_right hb)
  | @correct p P i a =>
    rename_i inst
    have he : inst = instFintypeSum (Fin p) Unit := Subsingleton.elim _ _
    subst inst
    have hm : (Fintype.card (Fin p) : ℝ) ≤ K * Fintype.card d := by
      simpa only [Fintype.card_fin] using (Nat.cast_le.mpr (Nat.le_succ p)).trans hp
    simp only [apply, Bank.permute_value, expose_rows]
    exact ⟨Bank.correct_value hl c _ _ _, Bank.correct_work hc hd hK hm _ _ _ _⟩

end RefEdit
end Feasibility.Edits.Controller
