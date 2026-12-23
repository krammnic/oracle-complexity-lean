import Feasibility.CenterScalars

/-!
# The matrix secant of the actual gradient

The gradient change is exactly a symmetric matrix times the displacement.
No matrix-valued integrals or assumptions about a Hessian are needed.
-/
noncomputable section
namespace Feasibility.Center
open Matrix Progress Determinant Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {A h k h' : ℝ}

/-- The diagonal ridge, cap term, and raw row quadratic forms with
arbitrary scalar weights. -/
def shape (l z : d → ℝ) (N : Matrix ι d ℝ) (w : ι → ℝ) (k : ℝ) :=
  diagonal l + k • vecMulVec z z +
    Nᵀ * (Matrix.of (fun i j => w i * N i j))

omit [Fintype d] in
theorem shape_symm (l z : d → ℝ) (N : Matrix ι d ℝ) (w : ι → ℝ) (k : ℝ) :
    (shape l z N w k).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  unfold shape
  rw [transpose_add,transpose_add,diagonal_transpose]
  congr 1
  · congr 1
    ext i j
    simp only [transpose_apply, Matrix.smul_apply, vecMulVec_apply]
    rw [mul_comm (z j)]
  · ext i j
    rw [transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [transpose_apply,of_apply]
    ring

theorem shape_action (l z : d → ℝ) (N : Matrix ι d ℝ) (w : ι → ℝ) (k : ℝ) (v : d → ℝ) :
    shape l z N w k *ᵥ v = diagonal l *ᵥ v + (k*(z ⬝ᵥ v)) • z +
      Nᵀ *ᵥ (fun i => w i * (N *ᵥ v) i) := by
  rw [shape,add_mulVec,add_mulVec,←mulVec_mulVec]
  congr 1
  · congr 1
    ext i
    simp only [mulVec, dotProduct, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply congrArg (fun b : ι → ℝ => Nᵀ *ᵥ b)
    ext i
    simp only [mulVec,dotProduct,of_apply,Finset.mul_sum,mul_assoc]

theorem shape_form (l z : d → ℝ) (N : Matrix ι d ℝ) (w : ι → ℝ) (k : ℝ) (v : d → ℝ) :
    v ⬝ᵥ shape l z N w k *ᵥ v = ridgeSq l v + k*(z ⬝ᵥ v)^2 +
      ∑ i, w i * ((N *ᵥ v) i)^2 := by
  rw [shape_action,dotProduct_add,dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_comm v z,dotProduct_mulVec v Nᵀ, vecMul_transpose]
  have hr : v ⬝ᵥ diagonal l *ᵥ v = ridgeSq l v := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    ring
  rw [hr, mul_assoc k,← sq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Raw-normal expression for the current quadratic metric. -/
theorem metric_raw (l z : d → ℝ) (N : Matrix ι d ℝ) (s : ι → ℝ) (v : d → ℝ)
    (hA : 0 ≤ A) (hh : 0 < h) :
    v ⬝ᵥ metric l N s z A h *ᵥ v = ridgeSq l v + capK A h*(z ⬝ᵥ v)^2 +
      ∑ i, 1/(s i)^2 * ((N *ᵥ v) i)^2 := by
  have hc : (augmented N s z A h *ᵥ v) (Sum.inr ()) =
      Real.sqrt (capK A h) * (z ⬝ᵥ v) := smul_dotProduct (Real.sqrt (capK A h)) z v
  have hi (i : ι) : (augmented N s z A h *ᵥ v) (Sum.inl i) = (N *ᵥ v) i / s i := by
    change (slackRows N s *ᵥ v) i = _
    simp only [slackRows, mulVec, of_apply, dotProduct, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [metric, gram_form, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,hi,hc,div_pow,mul_pow,Real.sq_sqrt (capK_nonneg hh hA)]
  have he (i : ι) : (N *ᵥ v) i ^ 2 / s i ^ 2 = 1/s i^2 * (N *ᵥ v) i ^ 2 := by ring
  simp_rw [he]
  ring

omit [Fintype d] [DecidableEq d] in
theorem unscale (N : Matrix ι d ℝ) (s b : ι → ℝ) :
    (slackRows N s)ᵀ *ᵥ b = Nᵀ *ᵥ (fun i => b i/s i) := by
  ext j
  apply Finset.sum_congr rfl
  intro i _
  simp only [transpose_apply,slackRows,of_apply]
  ring

def weights (l : d → ℝ) (N : Matrix ι d ℝ) (r s t : ι → ℝ) (i : ι) :=
  rowSec (score l (slackRows N r) i) (r i) (s i) (t i)

/-- The exact discrete Hessian along a single center change. -/
def secant (l z : d → ℝ) (N : Matrix ι d ℝ) (r s t : ι → ℝ) (A h h' : ℝ) :=
  shape l z N (weights l N r s t) (capSec A h h')

theorem gradient_step (l x z a : d → ℝ) (N : Matrix ι d ℝ)
    (r s t : ι → ℝ) (v : d → ℝ) (A : ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hh : 0 < h) (hh' : 0 < h') (hd : ∀ i, (N *ᵥ v) i = t i - s i)
    (hz : z ⬝ᵥ v = h' - h) :
    gradient l (x+v) z a N r t A h' =
      gradient l x z a N r s A h + secant l z N r s t A h h' *ᵥ v := by
  let coeffs := fun (s : ι → ℝ) i => coeff (score l (slackRows N r) i) (r i) (s i) / s i
  have he : (fun i => weights l N r s t i * (N *ᵥ v) i) = coeffs s - coeffs t := by
    ext i
    rw [hd i,Pi.sub_apply]
    exact (rowSec_eq (hr i) (hs i) (ht i) _).symm
  rw [gradient, gradient, unscale, unscale, mulVec_add, secant, shape_action,
    hz, ←capSec_eq hh hh' A, sub_smul, he, mulVec_sub]
  unfold coeffs
  abel

end Feasibility.Center
