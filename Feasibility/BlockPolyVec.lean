import Feasibility.GateBarrier
import Feasibility.BlockAssembly

/-!
# Polynomial maps in linear coordinates

Degree bounds for vector outputs are phrased via all scalar linear
functionals, so they are unchanged by each choice of packing the variables.
-/
noncomputable section
namespace Feasibility.Grid
open BlockWitness
open scoped RealInnerProductSpace
variable {I J X Y : Type} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] {D n : ℕ}

/-- A degree certificate independent of the choice of output basis. -/
def VectorPoly (D : ℕ) (f : (I → ℝ) → X) : Prop :=
  ∀ a : X →ₗ[ℝ] ℝ, Poly D (fun x => a (f x))

namespace VectorPoly
variable {f : (I → ℝ) → X} {g : (I → ℝ) → Y}

theorem map (hf : VectorPoly D f) (a : X →ₗ[ℝ] Y) :
    VectorPoly D (fun x => a (f x)) :=
  fun b => hf (b.comp a)

theorem product (hf : VectorPoly D f) (hg : VectorPoly D g) :
    VectorPoly D (fun x => (f x,g x)) := by
  intro a
  have h := (hf (a.comp (LinearMap.inl _ _ _))).add (hg (a.comp (LinearMap.inr _ _ _)))
  simpa only [LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,
    ← map_add,Prod.mk_add_mk,add_zero,zero_add] using h

theorem pi [Fintype J] {F : (I → ℝ) → J → X}
    (hF : ∀ i, VectorPoly D (fun x => F x i)) : VectorPoly D F := by
  classical
  intro a
  let e (i : J) := LinearMap.single ℝ (fun _ : J => X) i
  have he (x) : F x = ∑ i, e i (F x i) := by
    ext i
    simp [e,Finset.sum_apply,Pi.single_apply]
  have hh : (fun x => a (F x)) = fun x => ∑ i, a (e i (F x i)) :=
    funext fun x => (congrArg a (he x)).trans (map_sum a _ _)
  rw [hh]
  exact Poly.sum _ fun i _ => hF i (a.comp (e i))

theorem scalar {u : (I → ℝ) → ℝ} (hu : Poly D u) : VectorPoly D u := by
  intro b
  have he : (fun x => b (u x)) = fun x => b 1 * u x := by
    ext x
    rw [mul_comm, ← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  rw [he]
  exact hu.scale _

theorem coords [Fintype J] {F : (I → ℝ) → J → ℝ}
    (hF : ∀ i, Poly D (fun x => F x i)) : VectorPoly D F :=
  pi (fun i => scalar (hF i))

theorem vec {u : (I → ℝ) → Vec n} (hu : ∀ i, Poly D (fun x => u x i)) :
    VectorPoly D u := by
  have h : VectorPoly D (fun x => fun i => u x i) := coords hu
  exact h.map ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)

theorem coord {u : (I → ℝ) → Vec n} (hu : VectorPoly D u) (i : Fin n) :
    Poly D (fun x => u x i) := hu (EuclideanSpace.proj i).toLinearMap

theorem identity [Fintype I] : VectorPoly 1 (fun x : I → ℝ => x) := coords Poly.var

theorem affine (hf : VectorPoly D f) (v : (J → ℝ) → I → ℝ)
    (hv : ∀ i, Poly 1 (fun x => v x i)) : VectorPoly D (fun x => f (v x)) :=
  fun b => (hf b).affine v hv

theorem dot {u v : (I → ℝ) → Vec n} (hu : VectorPoly 1 u) (hv : VectorPoly D v) :
    Poly (D+1) (fun x => ⟪u x,v x⟫) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Poly.sum _ fun i _ => (hv.coord i).mul (hu.coord i)

theorem up {E : ℕ} (hf : VectorPoly D f) (h : D ≤ E) : VectorPoly E f :=
  fun b => (hf b).up h

theorem add {u : (I → ℝ) → X} (hf : VectorPoly D f) (hu : VectorPoly D u) :
    VectorPoly D (fun x => f x + u x) := by
  intro a
  simp only [map_add]
  exact (hf a).add (hu a)

theorem action {u : (I → ℝ) → Mat n} {v : (I → ℝ) → Vec n}
    (hu : VectorPoly 1 u) (hv : VectorPoly 1 v) :
    VectorPoly 2 (fun x => u x (v x)) := by
  let e : Fin n → Vec n := fun i => EuclideanSpace.single i 1
  have he (x) : v x = ∑ i, v x i • e i := by
    apply PiLp.ext
    intro i
    change v x i = (EuclideanSpace.proj i) (∑ j, v x j • e j)
    rw [map_sum]
    simp [e, EuclideanSpace.single_apply, apply_ite, mul_ite]
  intro a
  have hh : (fun x => a (u x (v x))) = fun x => ∑ i, v x i * a (u x (e i)) := by
    ext x
    conv => lhs; rw [he x]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [hh]
  exact Poly.sum _ fun i _ =>
    (hv.coord i).mul (hu (a.comp (LinearMap.applyₗ (R := ℝ) (M₂ := Vec n) (e i))))

end VectorPoly
end Feasibility.Grid
