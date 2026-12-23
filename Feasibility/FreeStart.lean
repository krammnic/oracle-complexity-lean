import Feasibility.FreeSearch
import Feasibility.FreeCap
import Feasibility.DeterminantRun

/-! # Empty lifted state with a valid initial potential bound -/

noncomputable section
namespace Feasibility.Free.Lift
open Determinant Endpoint Edits Matrix
open scoped Matrix

variable {d : Type} [Fintype d] [DecidableEq d] {l U A : ℝ}

def start (hl : 0 < l) (hU : 0 < U) (hA : 0 ≤ A) : Data (d ⊕ Unit) Empty :=
  empty (liftedRidge l U) capNormal (-A) U A
    (by
      intro i
      cases i with
      | inl _ => exact hl
      | inr _ => exact show 0 < 1 / U ^ 2 by positivity)
    hU hA

omit [DecidableEq d] in
theorem cap_dot (p : (d ⊕ Unit) → ℝ) : capNormal ⬝ᵥ p = -p (.inr ()) := by
  rw [dotProduct,Fintype.sum_sum_type]
  simp [capNormal,Fintype.sum_unique]

omit [DecidableEq d] in
theorem start_h (hl : 0 < l) (hU : 0 < U) (hA : 0 ≤ A) (p : (d ⊕ Unit) → ℝ) :
    (start hl hU hA).h p = -A - p (.inr ()) := by
  change -A + capNormal ⬝ᵥ p = _
  rw [cap_dot,sub_eq_add_neg]

omit [DecidableEq d] in
theorem vertical (hl : 0 < l) (p : (d ⊕ Unit) → ℝ) :
    p (.inr ()) ^ 2 / U ^ 2 ≤ ridgeSq (liftedRidge l U) p := by
  rw [ridgeSq,Fintype.sum_sum_type]
  simp only [liftedRidge,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
  have H : 0 ≤ ∑ j : d, l * p (.inl j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hl.le (sq_nonneg _)
  rw [one_div,inv_mul_eq_div]
  exact le_add_of_nonneg_left H

theorem start_live (hl : 0 < l) (hU : 0 < U) (hA : 0 ≤ A) :
    (start (d := d) hl hU hA).live 0 := by
  refine ⟨⟨fun _ => -A-1, fun i => i.elim, ?_⟩, ?_⟩
  · rw [start_h]
    linarith
  · intro p hp
    have H := hp.2
    rw [start_h] at H
    rw [start,empty_value,cap_dot,← sub_eq_add_neg]
    exact initial_cap hU hA H (vertical hl p)

end Feasibility.Free.Lift
