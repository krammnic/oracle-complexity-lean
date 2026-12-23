import Feasibility.DeterminantCenter
import Feasibility.DeterminantRecenter
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Exact rank-one edits of a regularized Gram matrix

Use the untouched rows as the base matrix. The same identities apply
to insertion, deletion (read backwards), and rescaling a reference row.
The base can have no rows. The ridge is required to be strictly positive.
-/
noncomputable section
namespace Feasibility.Edits
open Matrix Determinant
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {l : d → ℝ} {M : Matrix d d ℝ}

def extend (v : ι → ℝ) (x : ℝ) : ι ⊕ Unit → ℝ := Sum.elim v (fun _ => x)

def attach (B : Matrix ι d ℝ) (b : d → ℝ) : Matrix (ι ⊕ Unit) d ℝ :=
  Matrix.of (Sum.elim B (fun _ => b))

def quad (M : Matrix d d ℝ) (b : d → ℝ) := b ⬝ᵥ M⁻¹ *ᵥ b

def frac (p : ℝ) := p/(1+p)

def cross (l : d → ℝ) (B : Matrix ι d ℝ) (b : d → ℝ) (i : ι) :=
  B i ⬝ᵥ (gram l B)⁻¹ *ᵥ b

def drop (l : d → ℝ) (B : Matrix ι d ℝ) (b : d → ℝ) (i : ι) :=
  (cross l B b i)^2 / (1 + quad (gram l B) b)

theorem quad_nonneg (hM : M.PosDef) (b : d → ℝ) : 0 ≤ quad M b :=
  form_nonneg hM.inv _

theorem quad_pos (hM : M.PosDef) {b : d → ℝ} (hb : b ≠ 0) : 0 < quad M b := by
  have H := hM.inv.2 b hb
  rwa [star_trivial] at H

theorem score_eq_quad (l : d → ℝ) (B : Matrix ι d ℝ) (i : ι) :
    score l B i = quad (gram l B) (B i) := by
  rw [score,quad,dotProduct_mulVec]
  rfl

theorem quad_scale (M : Matrix d d ℝ) (b : d → ℝ) (k : ℝ) :
    quad M (k • b) = k^2 * quad M b := by
  simp only [quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

omit [Fintype d] in
theorem gram_attach (l : d → ℝ) (B : Matrix ι d ℝ) (b : d → ℝ) :
    gram l (attach B b) = gram l B + vecMulVec b b := by
  ext i j
  simp only [gram, Matrix.add_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, attach, of_apply, Sum.elim_inl, Sum.elim_inr, vecMulVec, add_assoc]

theorem det_rank (hM : M.PosDef) (b : d → ℝ) :
    (M + vecMulVec b b).det = M.det * (1 + quad M b) := by
  rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow hM.det_pos.ne'.isUnit]
  congr 1
  rw [det_unique, Matrix.add_apply, Matrix.one_apply_eq, quad, dotProduct_mulVec]
  rfl

theorem volume_attach (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ) :
    volume l (attach B b) = volume l B + Real.log (1 + quad (gram l B) b)/2 := by
  have hm := gram_pos hl B
  have hq := quad_nonneg hm b
  rw [volume, volume, gram_attach, det_rank hm, mul_div_right_comm,
    Real.log_mul (div_pos hm.det_pos (PosDef.diagonal hl).det_pos).ne' (by positivity)]
  ring

omit [DecidableEq d] in
theorem outer_mul (b x : d → ℝ) : vecMulVec b b *ᵥ x = (b ⬝ᵥ x) • b := by
  funext j
  simp only [mulVec, dotProduct, vecMulVec, of_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Sherman-Morrison on every right-hand side. -/
theorem inverse_rank (hM : M.PosDef) (b v : d → ℝ) :
    (M + vecMulVec b b)⁻¹ *ᵥ v =
      (M⁻¹ *ᵥ v) - ((b ⬝ᵥ M⁻¹ *ᵥ v)/(1+quad M b)) • (M⁻¹ *ᵥ b) := by
  have hp : 0 < 1 + quad M b := add_pos_of_pos_of_nonneg one_pos (quad_nonneg hM b)
  have hdet : IsUnit (M + vecMulVec b b).det := by
    rw [det_rank hM]
    exact (mul_pos hM.det_pos hp).ne'.isUnit
  apply mulVec_injective_of_isUnit ((M + vecMulVec b b).isUnit_iff_isUnit_det.mpr hdet)
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, add_mulVec, mulVec_sub,
    mulVec_smul, solved hM, solved hM, outer_mul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have he : b ⬝ᵥ M⁻¹ *ᵥ v - (b ⬝ᵥ M⁻¹ *ᵥ v)/(1+quad M b) * (b ⬝ᵥ M⁻¹ *ᵥ b) =
      (b ⬝ᵥ M⁻¹ *ᵥ v)/(1+quad M b) := by
    change _ - _ * quad M b = _
    field_simp
    ring
  rw [he, sub_add_cancel]

theorem symmetric (hM : M.PosDef) (u v : d → ℝ) :
    u ⬝ᵥ M⁻¹ *ᵥ v = v ⬝ᵥ M⁻¹ *ᵥ u := by
  have hs : M⁻¹ᵀ = M⁻¹ := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.inv.1
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

theorem quad_rank (hM : M.PosDef) (b v : d → ℝ) :
    quad (M + vecMulVec b b) v =
    quad M v - (v ⬝ᵥ M⁻¹ *ᵥ b)^2 / (1 + quad M b) := by
  rw [quad, inverse_rank hM, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    symmetric hM b v, ← mul_div_right_comm, ← sq]
  rfl

theorem new_score (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ) :
    score l (attach B b) (.inr ()) = frac (quad (gram l B) b) := by
  have hm := gram_pos hl B
  have hp := quad_nonneg hm b
  rw [score_eq_quad, gram_attach]
  change quad (gram l B + vecMulVec b b) b = _
  rw [quad_rank hm]
  change quad (gram l B) b - (quad (gram l B) b)^2 / _ = _
  rw [frac]
  field_simp
  ring

theorem old_score (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ) (i : ι) :
    score l (attach B b) (.inl i) = score l B i - drop l B b i := by
  rw [score_eq_quad, gram_attach, score_eq_quad]
  exact quad_rank (gram_pos hl B) b (B i)

theorem cross_sum (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ) :
    (∑ i, (cross l B b i)^2) ≤ quad (gram l B) b := by
  let v := (gram l B)⁻¹ *ᵥ b
  have H := Endpoint.gram_form l v B
  have he : gram l B *ᵥ v = b := solved (gram_pos hl B) b
  rw [he, dotProduct_comm] at H
  have hr : 0 ≤ Endpoint.ridgeSq l v := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hl j).le (sq_nonneg _)
  exact (le_add_of_nonneg_left hr).trans_eq H.symm

theorem drop_nonneg (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ) (i : ι) :
    0 ≤ drop l B b i := by
  have hp := quad_nonneg (gram_pos hl B) b
  unfold drop
  positivity

theorem drop_sum (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ) :
    (∑ i, drop l B b i) ≤ frac (quad (gram l B) b) := by
  have hp := quad_nonneg (gram_pos hl B) b
  unfold frac drop
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (cross_sum hl B b) (by positivity)

end Feasibility.Edits
