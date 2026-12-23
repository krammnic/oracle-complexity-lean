import Feasibility.ControllerCutoff

/-!
# The arithmetic iteration cutoff used by all scheduled solvers

The analytic idealSteps estimate is used only in the proof.
-/

noncomputable section
namespace Feasibility.Efficient
open Edits.Controller Profile
open Free (V)

abbrev cutoffSteps := arithmeticCutoff
def factor : ℝ := 4*(100*scale/Progress.α + 1)

theorem cutoff_le {n v : ℝ} (hn : 1 ≤ n) (hv : 0 ≤ v) :
    (cutoffSteps n v : ℝ) ≤ factor * (1+cost n v) :=
  arithmeticCutoff_le hn hv

theorem cutoff_ge {n v : ℝ} (hn : 1 ≤ n) (hv : 0 ≤ v) :
    100*scale/Progress.α * (1+cost n v) ≤ (cutoffSteps n v : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (idealSteps_le hn hv))

variable {d : Type} [Fintype d] [DecidableEq d] {D r lam : ℝ}

omit [DecidableEq d] in
theorem dim_ge_one (hn : 0 < (Fintype.card d : ℝ)) : 1 ≤ (Fintype.card d : ℝ) := by
  have h : 0 < Fintype.card d := by exact_mod_cast hn
  exact_mod_cast (show 1 ≤ Fintype.card d from h)

theorem short {k : ℕ} {B : Board (fun _ : d => lam) 0} {z : V d}
    (hlam : 0 < lam) (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r)
    (hl : lam = scale / (D^2/(Fintype.card d:ℝ)+r^2)) (hz : ‖z‖ ≤ D)
    (h : Valid (fun _ => hlam) 1 (le_refl 0) (⇑z) (margin r) (some 1) k B) :
    k < cutoffSteps (Fintype.card d) (D^2/r^2) := by
  exact (ideal_short hlam hn hr hl hz h).trans_le
    (idealSteps_le (dim_ge_one hn) (by positivity))

end Feasibility.Efficient
