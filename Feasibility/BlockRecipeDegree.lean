import Feasibility.BlockGradDegree

/-!
# Joint polynomial system directly from primal equations

A degree D bound on each set of primal equations and coordinates yields
a degree D+1 bound on the entire joint system, with no assumptions on
the degree of the derivatives or the packed coordinates.
-/
noncomputable section
namespace Feasibility

namespace Grid.VectorPoly
variable {I J X Y : Type} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] {D : ℕ}

theorem fst {f : (I → ℝ) → X × Y} (hf : VectorPoly D f) :
    VectorPoly D (fun x => (f x).1) := hf.map (LinearMap.fst _ _ _)

theorem snd {f : (I → ℝ) → X × Y} (hf : VectorPoly D f) :
    VectorPoly D (fun x => (f x).2) := hf.map (LinearMap.snd _ _ _)

theorem proj {f : (I → ℝ) → J → X} (hf : VectorPoly D f) (j : J) :
    VectorPoly D (fun x => f x j) := hf.map (LinearMap.proj j)

end Grid.VectorPoly

namespace BlockWitness.Recipe
open Grid Joint Coords
variable {d r h p c B D : ℕ} {I : Type} [Fintype I] (P : Recipe d r h p c D)

theorem lagrangian_degree (hD : 1 ≤ D) (i : Fin r)
    {θ : (I → ℝ) → Params d r h} {l : (I → ℝ) → Vec c} {y : (I → ℝ) → Vec p}
    (hθ : VectorPoly 1 θ) (hl : VectorPoly 1 l) (hy : VectorPoly 1 y) :
    Poly (D+1) (fun x => P.lagrangian i (θ x) (l x) (y x)) := by
  have h₁ := (hy (P.out i).toLinearMap).up (show 1 ≤ D+1 by omega)
  have h₂ := hθ.snd.snd.fst.dot ((hy.map (P.u i).toLinearMap).up hD)
  have h₃ := hl.dot (P.primal i θ y hθ hy)
  exact (h₁.add h₂).add h₃

theorem local_degree (hD : 1 ≤ D) (i : Fin r)
    {θ : (I → ℝ) → Params d r h} {z : (I → ℝ) → LocalPair p c}
    (hθ : VectorPoly 1 θ) (hz : VectorPoly 1 z) :
    VectorPoly (D+1) (fun x => P.localEqn i (θ x) (z x)) := by
  classical
  have hl (j : I) : Poly 1 (fun x : I ⊕ Fin p → ℝ => Grid.left x j) := Poly.var _
  have hr : VectorPoly 1 (Grid.right (I := I) (p := p)) :=
    VectorPoly.vec (fun j => Poly.var (Sum.inr (α := I) j))
  have hgrad := Grid.gradient (F := fun x => P.lagrangian i (θ x) (z x).2)
    (P.lagrangian_degree hD i (hθ.affine _ hl) (hz.snd.affine _ hl) hr) hz.fst
  exact hgrad.product ((P.primal i θ _ hθ hz.fst).up (Nat.le_succ _))

theorem degree (hD : 1 ≤ D)
    {z : (I → ℝ) → Variables d r h (LocalPair p c)}
    (hz : VectorPoly 1 z) : VectorPoly (D+1) (fun x => P.eqn (z x)) := by
  exact (VectorPoly.pi fun i => P.local_degree hD i hz.snd.snd (hz.snd.fst.proj i)).product
    (VectorPoly.pi fun i =>
      ((hz.fst.action (hz.snd.snd.fst.proj i)).up (show 2 ≤ D+1 by omega)).add
        ((P.coords i _ _ hz.snd.snd (hz.snd.fst.proj i).fst).up (Nat.le_succ _)))

theorem coords_degree (hD : 1 ≤ D) (j : OutCoord d r p c) :
    Poly (D+1) (fun x => rep (input d r h p c) (Coords.out d r p c) P.eqn x j) :=
  P.degree hD (VectorPoly.identity.map (input d r h p c).symm.toLinearMap)
    ((LinearMap.proj j).comp (Coords.out d r p c).toLinearEquiv.toLinearMap)

/-- The complete polynomial system with real stationarity derivatives. -/
def system (Q : Fin B → Recipe d r h p c D) (hD : 1 ≤ D) :
    System d r h p c B (D+1) where
  eqn b := (Q b).eqn
  degree b := (Q b).coords_degree hD

end BlockWitness.Recipe
end Feasibility
