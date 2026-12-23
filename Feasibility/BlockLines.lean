import Feasibility.BlockReduction
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Directional derivatives in the joint equation space -/

noncomputable section
namespace Feasibility.BlockWitness.Differential

variable {d r h p c : ℕ}

def OnLines (f : Variables d r h (LocalPair p c) → Equations d r (LocalPair p c))
    (P : Variables d r h (LocalPair p c)) (J : Differential d r h p c) : Prop :=
  ∀ v, HasDerivAt (fun t : ℝ => f (P + t • v)) (J v) 0

end Feasibility.BlockWitness.Differential
