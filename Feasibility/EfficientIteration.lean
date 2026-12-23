import Feasibility.EfficientFull
import Feasibility.EfficientMix
import Feasibility.EfficientGuard

/-!
# One iteration in the original dimension

The controller has either n or n+1 coordinates. Add the problem-specific
work to the entire slot reservation, even when some jobs finish early.
-/
noncomputable section
namespace Feasibility.Efficient
open Edits.Controller Schedule
open Free (V)

def iterationConstant (c : ℝ) := 4 * Tape.fullAllowance c + 34

theorem combined_slot {c n d w : ℝ} (hc : 1 ≤ c) (hn : 1 ≤ n) (hd : 0 ≤ d)
    (hle : d ≤ n + 1) (hw : w ≤ 34 * n) :
    Tape.fullAllowance c * d^2 + w ≤ iterationConstant c * n^2 := by
  have hf : 0 ≤ Tape.fullAllowance c := by
    have h₁ := Tape.allowance_nonneg (zero_le_one.trans hc)
    have h₂ := price_nonneg hc
    have h₃ : 0 ≤ ∑' j, term j := tsum_nonneg term_nonneg
    unfold Tape.fullAllowance constant mult
    positivity
  have h := pow_le_pow_left₀ hd (hle.trans (by linarith : n+1 ≤ 2*n)) 2
  unfold iterationConstant
  nlinarith only [hw, mul_le_mul_of_nonneg_left h hf, mul_le_mul_of_nonneg_left hn
    (zero_le_one.trans hn)]

variable {d : Type} [Fintype d] {c : ℝ}

theorem guarded_slot (hc : 1 ≤ c) (hd : 0 < Fintype.card d)
    (F : V d → ℝ × V d) (D : ℝ) (o x : V d) (s : Guard.Saved d) :
    Tape.fullAllowance c * (Fintype.card d : ℝ)^2 + Guard.probeCost F D o x s ≤
      iterationConstant c * (Fintype.card d : ℝ)^2 := by
  apply combined_slot hc (by exact_mod_cast hd) (by positivity) (by linarith)
  have := (Guard.per_probe F D o x s).2
  exact_mod_cast (show Guard.probeCost F D o x s ≤ 34 * Fintype.card d by omega)

theorem lifted_slot [DecidableEq d] {P : Lift.Params d} (hc : 1 ≤ c)
    (hd : 0 < Fintype.card d) (R : Lift.Frame P) (O : V d → ℝ × V d) :
    Tape.fullAllowance c * (Fintype.card (d ⊕ Unit) : ℝ)^2 +
      Lift.Mix.work R (O (Lift.Mix.point R)) ≤ iterationConstant c * (Fintype.card d : ℝ)^2 := by
  apply combined_slot hc (by exact_mod_cast hd) (by positivity) (by simp)
  exact_mod_cast (Lift.Mix.step_spec hd R O).2.2.2

end Feasibility.Efficient
