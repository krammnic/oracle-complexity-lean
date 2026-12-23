import Feasibility.BlockPolyVec

/-!
# Primal equations defining a joint polynomial description

The degree hypotheses concern only the primal constraints and reconstructed
coordinates. The stationarity rows are defined by true derivatives.
-/
noncomputable section
namespace Feasibility.BlockWitness
open Grid Joint
open scoped RealInnerProductSpace

structure Recipe (d r h p c D : ℕ) where
  out : Fin r → Vec p →L[ℝ] ℝ
  u : Fin r → Vec p →L[ℝ] Vec r
  G : Fin r → Params d r h → Vec p → Vec c
  R : Fin r → Params d r h → Vec p → Vec d
  primal : ∀ {I : Type} [Fintype I] (i : Fin r)
    (θ : (I → ℝ) → Params d r h) (y : (I → ℝ) → Vec p),
    VectorPoly 1 θ → VectorPoly 1 y → VectorPoly D (fun x => G i (θ x) (y x))
  coords : ∀ {I : Type} [Fintype I] (i : Fin r)
    (θ : (I → ℝ) → Params d r h) (y : (I → ℝ) → Vec p),
    VectorPoly 1 θ → VectorPoly 1 y → VectorPoly D (fun x => R i (θ x) (y x))

namespace Recipe
variable {d r h p c D B : ℕ} (P : Recipe d r h p c D)

def lagrangian (i : Fin r) (θ : Params d r h) (l : Vec c) (y : Vec p) :=
  P.out i y + ⟪θ.2.2.1,P.u i y⟫ + ⟪l,P.G i θ y⟫

def localEqn (i : Fin r) (θ : Params d r h) (z : LocalPair p c) : LocalPair p c :=
  (riesz p (fderiv ℝ (P.lagrangian i θ z.2) z.1), P.G i θ z.1)

def eqn (z : Variables d r h (LocalPair p c)) : Equations d r (LocalPair p c) :=
  (fun i => P.localEqn i z.2.2 (z.2.1 i),
    fun i => z.1 (z.2.2.1 i) + P.R i z.2.2 (z.2.1 i).1)

end Recipe
end Feasibility.BlockWitness
