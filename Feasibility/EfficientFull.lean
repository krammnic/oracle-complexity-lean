import Feasibility.EfficientAcceleration
import Feasibility.CostDispatch
import Feasibility.ControllerSchurUnit
import Feasibility.ControllerRatio

/-! # Full schedule charges for the actual smooth oracle trace -/
noncomputable section
namespace Feasibility.Efficient.Lift
open Edits.Controller
open Free (V)

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The discrete quota searches and initialization are covered on the
actual online smooth tape. The multiplication cost coefficient is normalized. -/
theorem loop_full (O : V d → ℝ × V d) (P : Params d) (k : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    let R := loop O k (beginRun P)
    R.t = k ∧ Budget P.U (initial P.hu P.A P.lam) R.mem.tape (dim_pos d) a R.t R.B ∧
    Accounted P.U (initial P.hu P.A P.lam) R.mem.tape (dim_pos d) ha R.t R.B ∧
    ∀ u, R.mem.tape.reserved (dim_pos d) a u ≤
      R.mem.tape.H.slot (levels (dim_pos d)) u (30 * Schedule.coeff a Tape.rowFactor)
        (Fintype.card (d ⊕ Unit)) :=
  ⟨(loop_cost O P k (zero_le_one.trans ha)).1,
    (loop O k (beginRun P)).mem.full_budget (dim_pos d) (ridge_pos P.hl P.hu) P.ha ha⟩

end Feasibility.Efficient.Lift
