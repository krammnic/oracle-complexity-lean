import Feasibility.FreeLoop
import Feasibility.ReductionsAccelerationRestart
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Borel updates for the smooth first-order algorithms

These maps are defined on all replies. In particular neither the sign of a slack
nor a consistency condition on the oracle is used to establish measurability. -/

noncomputable section
namespace Feasibility.Free.Lift
open Reductions Acceleration

variable {d T : Type} [Fintype d] [MeasurableSpace T]

theorem measurable_spatial {o : T → V d} {p : T → (d ⊕ Unit) → ℝ}
    (ho : Measurable o) (hp : Measurable p) :
    Measurable fun t => spatial (o t) (p t) := by
  apply ho.add
  apply (EuclideanSpace.equiv d ℝ).symm.continuous.measurable.comp
  exact measurable_pi_iff.mpr fun i => hp.eval (a := Sum.inl i)

theorem measurable_dir {g : T → V d} (hg : Measurable g) :
    Measurable fun t => dir (g t) := by
  apply measurable_pi_iff.mpr
  rintro (i | u)
  · exact (((EuclideanSpace.equiv d ℝ).continuous.measurable.comp hg).eval (a := i)).neg
  · exact measurable_const

theorem measurable_update {y q g : T → V d} {L s : T → ℝ}
    (hy : Measurable y) (hq : Measurable q) (hg : Measurable g)
    (hL : Measurable L) (hs : Measurable s) :
    Measurable fun t => update (y t) (q t) (g t) (L t) (s t) :=
  ((measurable_const.sub hs).smul hy).add (hs.smul (hq.sub (hL.inv.smul hg)))

theorem measurable_mix {y z : T → V d} (a b : ℝ)
    (hy : Measurable y) (hz : Measurable z) :
    Measurable fun t => mix a b (y t) (z t) :=
  measurable_const.smul ((measurable_const.smul hy).add (measurable_const.smul hz))

theorem measurable_test {F : T → ℝ} {r : T → ℝ × V d}
    (L : ℝ) (hF : Measurable F) (hr : Measurable r) :
    Measurable fun t => F t - (r t).1 + ‖(r t).2‖^2 / (2 * L) :=
  (hF.sub hr.fst).add ((hr.snd.norm.pow_const (2 : ℕ)).div measurable_const)

end Feasibility.Free.Lift
