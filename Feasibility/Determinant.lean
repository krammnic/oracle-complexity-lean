import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint determinant estimates

For two positive definite matrices, apply log t ≤ t - 1 to the eigenvalues
after a congruence by the square root of the inverse comparison matrix.
Choosing a diagonal comparison whose entries are constant on each of
the two coordinate blocks yields the spatial and cap charges together.
No block determinant inequality or spectral data are assumed.
-/

noncomputable section
namespace Feasibility.Determinant

open Matrix
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

theorem log_det_le_trace {M : Matrix d d ℝ} (hM : M.PosDef) :
    Real.log M.det ≤ M.trace - Fintype.card d := by
  have ht : M.trace = ∑ i, hM.1.eigenvalues i := by
    conv_lhs => rw [hM.1.spectral_theorem, trace_mul_cycle, unitary.coe_star_mul_self,
      one_mul, trace_diagonal]
    rfl
  rw [hM.1.det_eq_prod_eigenvalues, ht]
  change Real.log (∏ i, hM.1.eigenvalues i) ≤ _
  rw [Real.log_prod _ _ (fun i _ => (hM.eigenvalues_pos i).ne')]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i))
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, Finset.card_univ] using h

/-- Concavity bound for log det at an arbitrary positive definite matrix. -/
theorem log_det_ratio_le {X Y : Matrix d d ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    Real.log (Y.det / X.det) ≤ (X⁻¹ * Y).trace - Fintype.card d := by
  let R := hX.inv.posSemidef.sqrt
  have hs : R * R = X⁻¹ := hX.inv.posSemidef.sqrt_mul_self
  have hr : Rᴴ = R := hX.inv.posSemidef.posSemidef_sqrt.1
  have hu : IsUnit R := by
    apply (isUnit_pow_iff (two_ne_zero : (2 : ℕ) ≠ 0)).mp
    rw [sq, hs]
    exact hX.inv.isUnit
  have hp := hY.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
  rw [hr] at hp
  have h := log_det_le_trace hp
  rw [trace_mul_cycle, hs, det_mul_right_comm, hs, det_mul, det_nonsing_inv,
    Ring.inverse_eq_inv, mul_comm, ← div_eq_mul_inv] at h
  exact h

/-- The ridge plus the Gram matrix of rows divided by their slacks. -/
def gram (l : d → ℝ) (B : Matrix ι d ℝ) : Matrix d d ℝ :=
  diagonal l + Bᵀ * B

theorem gram_pos {l : d → ℝ} (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) :
    (gram l B).PosDef := by
  apply (PosDef.diagonal hl).add_posSemidef
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self B

/-- A diagonal comparison. Only the sum of the ratios of diagonal
entries is needed. The comparison may vary between coordinates. -/
theorem gram_bound {l u : d → ℝ} (B : Matrix ι d ℝ)
    (hl : ∀ j, 0 < l j) (hu : ∀ j, 0 < u j)
    (hs : (∑ j, (1 + (∑ i, (B i j)^2) / l j) / u j) ≤ (Fintype.card d : ℝ)) :
    Real.log ((gram l B).det / (diagonal l).det) ≤ ∑ j, Real.log (u j) := by
  let v : d → ℝ := fun j => l j * u j
  have hv : ∀ j, 0 < v j := fun j => mul_pos (hl j) (hu j)
  have hi : (diagonal v)⁻¹ = diagonal (fun j => (v j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    have he : (fun j => v j * (v j)⁻¹) = fun _ => (1 : ℝ) :=
      funext fun j => mul_inv_cancel₀ (hv j).ne'
    rw [he, diagonal_one]
  have ht : ((diagonal v)⁻¹ * gram l B).trace ≤ Fintype.card d := by
    rw [hi, trace]
    refine le_trans (le_of_eq ?_) hs
    apply Finset.sum_congr rfl
    intro j _
    rw [diag_apply, diagonal_mul]
    simp only [gram, Matrix.add_apply, diagonal_apply_eq,
      Matrix.mul_apply, transpose_apply, ← sq, v]
    have hj := hl j
    have huj := hu j
    field_simp
  have h := (log_det_ratio_le (PosDef.diagonal hv) (gram_pos hl B)).trans (sub_nonpos.mpr ht)
  rw [Real.log_div (gram_pos hl B).det_pos.ne' (PosDef.diagonal hv).det_pos.ne',
    det_diagonal, Real.log_prod _ _ (fun j _ => (hv j).ne')] at h
  rw [Real.log_div (gram_pos hl B).det_pos.ne' (PosDef.diagonal hl).det_pos.ne',
    det_diagonal, Real.log_prod _ _ (fun j _ => (hl j).ne')]
  have he (j : d) : Real.log (v j) = Real.log (l j) + Real.log (u j) :=
    Real.log_mul (hl j).ne' (hu j).ne'
  simp_rw [he] at h
  rw [Finset.sum_add_distrib] at h
  linarith only [h]

def rows (s : ι → ℝ) (a : ι → EuclideanSpace ℝ d) : Matrix ι d ℝ :=
  Matrix.of (fun i j => a i j / s i)

omit [DecidableEq d] in
/-- The normalized trace per spatial coordinate is the same for positive
and negative row orientations. -/
theorem spatial_sum {lam : ℝ} (s : ι → ℝ) (a : ι → EuclideanSpace ℝ d)
    (hn : 0 < (Fintype.card d : ℝ)) (hlam : 0 < lam) :
    (∑ j, (1 + (∑ i, (rows s a i j)^2) / lam) /
      (1 + (∑ i, ‖a i‖ ^ 2 / (s i ^ 2 * lam)) / (Fintype.card d : ℝ))) =
      (Fintype.card d : ℝ) := by
  have he : (∑ j, (∑ i, (rows s a i j)^2) / lam) =
      ∑ i, ‖a i‖ ^ 2 / (s i ^ 2 * lam) := by
    rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [rows, of_apply, div_pow, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs, ← Finset.sum_div]
    ring
  rw [← Finset.sum_div, Finset.sum_add_distrib, he, Finset.sum_const, Finset.card_univ, nsmul_one]
  apply (div_eq_iff (by positivity)).mpr
  rw [mul_add, mul_one, mul_div_cancel₀ _ hn.ne']

/-- The separation determinant estimate on an arbitrary finite collection
of retained rows. No bound on a row norm or slack has been used yet. -/
theorem separation_bound {lam : ℝ} (s : ι → ℝ) (a : ι → EuclideanSpace ℝ d)
    (hn : 0 < (Fintype.card d : ℝ)) (hlam : 0 < lam) :
    Real.log ((gram (fun _ => lam) (rows s a)).det / lam ^ (Fintype.card d)) ≤
      (Fintype.card d : ℝ) * Real.log (1 + (∑ i, ‖a i‖ ^ 2 / (s i ^ 2 * lam)) /
        (Fintype.card d : ℝ)) := by
  let u := 1 + (∑ i, ‖a i‖ ^ 2 / (s i ^ 2 * lam)) / (Fintype.card d : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have h := gram_bound (rows s a) (l := fun _ => lam) (u := fun _ => u)
    (fun _ => hlam) (fun _ => hu) (spatial_sum s a hn hlam).le
  simpa only [det_diagonal, Finset.prod_const, Finset.card_univ, Finset.sum_const, nsmul_eq_mul]
    using h

end Feasibility.Determinant
