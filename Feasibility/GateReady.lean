import Feasibility.GateTrial
import Feasibility.GateWires

/-!
# Guarded paths with explicit auxiliary wires

For n guards the auxiliary graph uses n+1 outputs. Its final scalar is
the rational barrier, with the original primal variables in its denominator.
-/
noncomputable section
namespace Feasibility.Gate.Guarded
open BlockWitness BlockWitness.Cube
variable {d r h p c B D L n E : ℕ} {ℓ : ℝ} {T : Mat d}

def evaluation (G : Guarded T r p c L n E ℓ) : G.Evaluation :=
  fun w j => Wires.build (G.P w j) (G.degree w j)

def concrete (G : Guarded T r p c L n E ℓ)
    (s : System d r h (p+(n+1)) (c+(n+1)) B D) := G.Uniform s G.evaluation

theorem ready {S : Type*} (s : System d (r+1) h (p+(n+1)) (c+(n+1)) B D)
    (L nG : ℕ) (ℓ : ℝ) (Good : MatrixDraw d → S → Prop)
    (hg : ∀ u a, ¬ Good u a → ∃ G : Guarded (matrix u) (r+1) p c L n nG ℓ,
      G.concrete s) : BlockWitness.Paths s L ℓ Good := by
  apply paths s L nG ℓ Good
  intro u a ha
  obtain ⟨G,hG⟩ := hg u a ha
  exact ⟨G,G.evaluation,hG⟩

end Feasibility.Gate.Guarded
