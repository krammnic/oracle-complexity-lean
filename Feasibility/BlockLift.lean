import Feasibility.BlockCharts

/-!
# Additional wires for evaluation of the barrier

A system of equations for auxiliary wires uniquely evaluates an output
coordinate. The derivative in just those wires is nonsingular along the
graph. This preserves the regularity of a guarded level.
-/
noncomputable section
namespace Feasibility.BlockWitness
open Set Function

structure Wires (p n : ℕ) (f : Vec p → ℝ) where
  eval : Vec p → Vec n
  equations : Vec p × Vec n → Vec n
  out : Fin n
  cont : Continuous eval
  smooth : ∀ y, ContDiffAt ℝ 2 equations y
  graph : ∀ x z, equations (x,z) = 0 ↔ z = eval x
  rank : ∀ x, Function.Bijective (fderiv ℝ (fun z => equations (x,z)) (eval x))
  value : ∀ x, eval x out = f x

end Feasibility.BlockWitness
