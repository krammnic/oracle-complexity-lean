import Feasibility.BlockRecipe

/-!
# Polynomial degree of the gradient in Euclidean coordinates

Add a disjoint set of coordinates for the primal variables before
differentiating. This keeps the parameters and multipliers fixed.
Only after differentiation are the actual primal inputs substituted.
-/
noncomputable section
namespace Feasibility.Grid
open BlockWitness
open scoped RealInnerProductSpace
variable {p D : ℕ} {I : Type} {F : (I → ℝ) → Vec p → ℝ}

def pair (x : I → ℝ) (y : Vec p) : I ⊕ Fin p → ℝ :=
  Sum.elim x (fun i => y i)

def left (w : I ⊕ Fin p → ℝ) (i : I) := w (.inl i)
def right (w : I ⊕ Fin p → ℝ) : Vec p :=
  (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm (fun j => w (.inr j))

@[simp] theorem left_pair (x : I → ℝ) (y : Vec p) : left (pair x y) = x := rfl
@[simp] theorem right_pair (x : I → ℝ) (y : Vec p) : right (pair x y) = y := rfl

theorem analytic_second
    (hf : Poly D (fun w => F (left w) (right w))) (x : I → ℝ) (y : Vec p) :
    AnalyticAt ℝ (F x) y := by
  apply hf.analytic_comp (pair x) y
  rintro (j|j)
  · exact analyticAt_const (v := x j)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) j).analyticAt y

variable [DecidableEq I]

theorem vary_pair (x : I → ℝ) (y : Vec p) (i : Fin p) (t : ℝ) :
    vary (pair x y) (.inr i) t = pair x (y + t • EuclideanSpace.single i 1) := by
  funext j
  rcases j with j | j
  · simp [pair,vary]
  · by_cases h : j = i <;> simp [pair,vary,EuclideanSpace.single_apply,h]

theorem partial_eq_gradient (hf : Poly D (fun w => F (left w) (right w)))
    (x : I → ℝ) (y : Vec p) (i : Fin p) :
    partialAt (fun w => F (left w) (right w)) (.inr i) (pair x y) =
      riesz p (fderiv ℝ (F x) y) i := by
  have hm := (analytic_second hf x y).differentiableAt.hasFDerivAt
  have hd := hm.comp_hasDerivAt_of_eq 0
    (Joint.line_deriv y (EuclideanSpace.single i 1)) (by simp)
  simp only [partialAt,vary_pair,left_pair,right_pair]
  simp only [Function.comp_def] at hd
  rw [hd.deriv, ← riesz_apply]
  simp [EuclideanSpace.inner_single_right]

theorem gradient (hf : Poly D (fun w => F (left w) (right w)))
    {y : (I → ℝ) → Vec p} (hy : VectorPoly 1 y) :
    VectorPoly D (fun x => riesz p (fderiv ℝ (F x) (y x))) := by
  apply VectorPoly.vec
  intro i
  have hp (j : I ⊕ Fin p) : Poly 1 (fun x => pair x (y x) j) := by
    rcases j with j | j
    · exact Poly.var _
    · exact hy.coord _
  simpa only [partial_eq_gradient hf] using
    (hf.partialAt (.inr i)).affine (fun x => pair x (y x)) hp

end Feasibility.Grid
