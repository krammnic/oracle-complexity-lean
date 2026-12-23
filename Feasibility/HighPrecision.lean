import Feasibility.WordBox
import Feasibility.BlockCubeDomain

/-!
# High-precision separation with bounded-arity partial scalar operations

The constants are chosen before the dimension, code, real constants,
initial state and radii. No condition on the intermediate states or
the structure of the execution is required.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.PartialOp
open Gate BlockWitness FixedReplay Real
open ScaleBox (Box Budget)
variable {a b m D : ℕ} (ι : Type) [Fintype ι]

/-- Joint charge on a fixed map, without a call cap. -/
theorem joint (ha : 3 ≤ a) (hm : 1 ≤ m) (hD : 2 ≤ D) (b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ R ε : ℝ, 0 < R → 0 < ε → (n:ℝ) ≤ log (R/ε) →
    ∀ (lib : ι → PartialOp a b m D) (K H : Type) (code : K → Command n a b K H ι)
      (start : Option K × (H → ℝ)),
    let f := (machine lib code).step
    Correct f start (Box n R ε) ε → Terminates f start (Box n R ε) ε →
    ∃ (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      Box n R ε z ∧ Valid O z ε ∧ f (run f O start k).1 = .output w ∧ ‖w-z‖ ≤ ε ∧
      c * (n:ℝ)^3 * log (n*R/ε) ≤
        ((run f O start k).2.1:ℝ) + (n:ℝ)*(run f O start k).2.2 := by
  let C := WordMachine.cost (ι × Fin (b+1)) a (b+1) (m+1) D
  refine ⟨alpha C/32768,div_pos (alpha_pos C) (by norm_num),
    ⌈Cube.cutoff (Cube.allowance (budget C))⌉₊,?_⟩
  intro n hn R ε hR he hl lib K H code start f hc ht
  exact (machine lib code).box_joint (library hD lib) ha (by omega) hD (recognized hD lib code)
    hR he (Nat.ceil_le.mp hn) hl hc ht

/-- On a *single* hard ball and a single fixed oracle, both scalar
bounds hold for the same terminating run. This is an average over calls. -/
theorem high_precision (ha : 3 ≤ a) (hm : 1 ≤ m) (hD : 2 ≤ D) (b : ℕ)
    {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ R ε : ℝ, 0 < R → 0 < ε → (n:ℝ) ≤ log (R/ε) →
    ∀ (lib : ι → PartialOp a b m D) (K H : Type) (code : K → Command n a b K H ι)
      (start : Option K × (H → ℝ)),
    let f := (machine lib code).step
    Correct f start (Box n R ε) ε → Terminates f start (Box n R ε) ε →
    Budget f start A R ε →
    ∃ (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      Box n R ε z ∧ Valid O z ε ∧ f (run f O start k).1 = .output w ∧ ‖w-z‖ ≤ ε ∧
      0 < (run f O start k).2.2 ∧
      c * (n:ℝ)^3 * log (n*R/ε) ≤ ((run f O start k).2.1:ℝ) ∧
      c' * (n:ℝ)^2 ≤ ((run f O start k).2.1:ℝ) / (run f O start k).2.2 := by
  let C := WordMachine.cost (ι × Fin (b+1)) a (b+1) (m+1) D
  refine ⟨alpha C/65536,div_pos (alpha_pos C) (by norm_num),
    alpha C/(65536*A),div_pos (alpha_pos C) (by positivity),⌈threshold (budget C) A⌉₊,?_⟩
  intro n hn R ε hR he hl lib K H code start f hc ht hq
  exact (machine lib code).box_cubic (library hD lib) ha (by omega) hD (recognized hD lib code)
    hA hR he (Nat.ceil_le.mp hn) hl hc ht hq

end Feasibility.Survivors.Trial.PartialOp
