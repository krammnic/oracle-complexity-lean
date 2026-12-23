import Feasibility.BlockLifted
import Feasibility.GateWireDegree
import Feasibility.BlockRecipe

/-!
# One guarded template, repeated on all columns

A template sees only the current column, a shared parameter list, the
complementary coordinates, and the primal variables. This construction
supplies the barrier wires and a single recipe for every number of guards.
-/
noncomputable section
namespace Feasibility.Gate
open BlockWitness Grid BlockWitness.Joint
abbrev Context (d r h : ℕ) := Vec d × Vec h × Vec r

structure Template (d r h p c a D : ℕ) where
  u : Vec p →L[ℝ] Vec r
  join : Vec r × Vec r →L[ℝ] Vec d
  g : Context d r h → Vec p → Vec c
  test : Context d r h → Fin a → (Fin p → ℝ) → ℝ
  rows : ∀ {I : Type} [Fintype I] (t : (I → ℝ) → Context d r h) (y : (I → ℝ) → Vec p),
    VectorPoly 1 t → VectorPoly 1 y → VectorPoly D (fun x => g (t x) (y x))
  guards : ∀ {I : Type} [Fintype I] (t : (I → ℝ) → Context d r h) (y : (I → ℝ) → Vec p),
    VectorPoly 1 t → VectorPoly 1 y → ∀ j, Poly D (fun x => test (t x) j (y x))

namespace Template
variable {d r h p c a D : ℕ} (M : Template d r h p c a D)
open BlockWitness.Wires

def column (i : Fin r) : Params d r h →ₗ[ℝ] Context d r h where
  toFun t := (t.1 i,t.2.1,t.2.2.2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extend (t : Context d r h) (y : Vec (p+(a+1))) :=
  (split c (a+1)).symm
    (M.g t (base p (a+1) y),
     Gate.Wires.eqs (M.test t) D (base p (a+1) y) (split p (a+1) y).2)

theorem bounded {I : Type} [Fintype I]
    (t : (I → ℝ) → Context d r h) (y : (I → ℝ) → Vec (p+(a+1)))
    (ht : VectorPoly 1 t) (hy : VectorPoly 1 y) :
    VectorPoly (2*D+3) (fun x => M.extend (t x) (y x)) := by
  let X := fun x => base p (a+1) (y x)
  let Z := fun x => (split p (a+1) (y x)).2
  have hX : VectorPoly 1 X := hy.map (base p (a+1)).toLinearMap
  have hZ : VectorPoly 1 Z :=
    (hy.map (split p (a+1)).toLinearEquiv.toLinearMap).map (LinearMap.snd ℝ _ _)
  have hF : VectorPoly (2*D+3) (fun x => Gate.Wires.eqs (M.test (t x)) D (X x) (Z x)) := by
    apply VectorPoly.vec
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [Wires.first]
      exact (((hZ.coord 0).mul (Wires.radial_poly X hX.coord)).up (by omega)).sub
        ((Poly.const _).up (by omega))
    | succ i =>
      simp only [Wires.step]
      exact (((hZ.coord i.succ).mul ((Wires.radial_poly X hX.coord).power D)).up (by omega)).sub
        (((hZ.coord i.castSucc).mul (M.guards t X ht hX i)).up (by omega))
  exact (((M.rows t X ht hX).up (show D ≤ 2*D+3 by omega)).product hF).map
    (split c (a+1)).symm.toLinearEquiv.toLinearMap

def recipe : Recipe d r h (p+(a+1)) (c+(a+1)) (2*D+3) where
  out _ := (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last a)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (split p (a+1)).toContinuousLinearMap)
  u _ := M.u.comp (base p (a+1))
  G i t := M.extend (column i t)
  R i t y := M.join (M.u (base p (a+1) y),t.2.2.2 i)
  primal i t y ht hy := M.bounded _ _ (ht.map (column i)) hy
  coords i t y ht hy := by
    have hu := hy.map (M.u.comp (base p (a+1))).toLinearMap
    have hv : VectorPoly 1 (fun x => (t x).2.2.2 i) :=
      (ht.map (column i)).map ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))
    exact (((hu.product hv).map M.join.toLinearMap).up (by omega))

end Template
end Feasibility.Gate
