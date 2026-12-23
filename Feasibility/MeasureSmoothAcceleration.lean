import Feasibility.MeasureSmoothSteps
import Feasibility.Adaptive

/-! # Accelerated blocks as measurable decision trees
The accelerated method may restart at a point computed from earlier replies.
We therefore work with a measurable family of initial points throughout. -/

noncomputable section
namespace Feasibility.Free.Lift
open Reductions Acceleration

variable {d T : Type} [Fintype d] [MeasurableSpace T]
abbrev SmoothFamily (d : Type) [Fintype d] {T Y : Type}
    [MeasurableSpace T] [MeasurableSpace Y] (k : T → (V d → ℝ × V d) → Y × ℕ) :=
  Adaptive (fun _ => True) k

theorem run_adaptive {o : T → V d} (ho : Measurable o) (L : ℝ) (k : ℕ) :
    SmoothFamily d (fun t O => (run (fun z => (O z).2) L (o t) k,k)) := by
  induction k with
  | zero => exact Adaptive.done (fun t => (o t,o t)) (ho.prodMk ho)
  | succ k ih =>
    let q := fun s : V d × V d => mix (weight L k) (increment L k) s.1 s.2
    have hq : Measurable q := measurable_mix _ _ measurable_fst measurable_snd
    let g := fun (s : V d × V d) (r : ℝ × V d) =>
      (q s - L⁻¹ • r.2,s.2 - increment L k • r.2)
    apply ih.bind (fun _ s O => (g s (O (q s)),1))
    refine Adaptive.one (fun s : T × V d × V d => q s.2) (hq.comp measurable_snd) (fun _ => trivial)
      (fun s => g s.2) ?_
    exact ((hq.comp measurable_fst.snd).sub
      (measurable_const.smul measurable_snd.snd)).prodMk
      (measurable_fst.snd.snd.sub (measurable_const.smul measurable_snd.snd))

theorem blocks_adaptive {o : T → V d} (ho : Measurable o) (L q : ℝ) (k : ℕ) :
    SmoothFamily d (fun t O =>
      (repeatBlocks (fun z => (O z).2) L q (o t) k,k*Iteration.budget (4*q))) := by
  induction k with
  | zero =>
    rw [zero_mul]
    exact Adaptive.done o ho
  | succ k ih =>
    rw [Nat.succ_mul]
    apply ih.bind (fun _ s O =>
      ((run (fun z => (O z).2) L s (Iteration.budget (4*q))).1,Iteration.budget (4*q)))
    exact (run_adaptive (d := d) measurable_snd L (Iteration.budget (4*q))).map
      (fun _ s => s.1) measurable_snd.fst

theorem acceleration_adaptive {o : T → V d} (ho : Measurable o) (L μ D δ : ℝ) :
    SmoothFamily d (fun t O => Acceleration.solve (fun z => (O z).2) L μ D δ (o t)) := by
  dsimp only [Acceleration.solve]
  split
  · exact (run_adaptive ho _ _).map (fun _ s => s.1) measurable_snd.fst
  · exact blocks_adaptive ho _ _ _

end Feasibility.Free.Lift
