import Feasibility.MeasureSmoothSteps
import Feasibility.FreeSelectorValue

/-! # The cap and the query point for a measurable lifted state -/
noncomputable section
namespace Feasibility.Free
variable {d ι T : Type} [Fintype d] [MeasurableSpace T]

theorem Data.Observable.decrease {P : T → Data d ι} {x : T → d → ℝ}
    (hP : Data.Observable P) (hx : Measurable x) :
    Data.Observable (fun t => (P t).decrease (x t)) := by
  refine ⟨hP.l,hP.M,hP.b,hP.ρ,?_,hP.v,hP.U,hP.A⟩
  have hh := hP.h hx
  exact hP.H.sub ((measurable_const.mul (hh.pow_const (2 : ℕ))).div (hh.add hP.A))

namespace Lift
variable [Fintype ι] [DecidableEq d] {P : T → Data (d ⊕ Unit) ι}

theorem measurable_theta (hP : Data.Observable P)
    (hx : Measurable fun t => (P t).pick) :
    Measurable fun t => theta (P t) :=
  (hP.h hx).div ((hP.h hx).add hP.A)

theorem measurable_step (hP : Data.Observable P)
    (hx : Measurable fun t => (P t).pick) :
    Measurable fun t => step (P t) :=
  (measurable_const.mul (measurable_theta hP hx)).mul (hP.h hx)

theorem measurable_point {o y : T → V d} (ho : Measurable o) (hy : Measurable y)
    (hP : Data.Observable P) (hx : Measurable fun t => (P t).pick) :
    Measurable fun t => point (o t) (y t) (P t) :=
  ((measurable_const.sub (measurable_theta hP hx)).smul hy).add
    ((measurable_theta hP hx).smul (measurable_spatial ho hx))

end Lift
end Feasibility.Free
