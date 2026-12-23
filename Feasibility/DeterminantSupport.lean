import Feasibility.Determinant

/-!
# Supporting inequality for log slacks

A direct finite-dimensional proof. Simultaneously diagonalize the two
Gram forms by congruence and apply scalar log concavity to each new
basis vector. The resulting row weights sum to the leverage scores.
-/

noncomputable section
namespace Feasibility.Determinant

open Matrix
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

theorem simultaneous {X Y : Matrix d d ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    ∃ (Q : Matrix d d ℝ) (v : d → ℝ), Q * Qᵀ = X⁻¹ ∧ Qᵀ * X * Q = 1 ∧
      Qᵀ * Y * Q = diagonal v ∧ (∀ j, 0 < v j) ∧
      Real.log (Y.det / X.det) = ∑ j, Real.log (v j) := by
  let R := hX.inv.posSemidef.sqrt
  have hs : R * R = X⁻¹ := hX.inv.posSemidef.sqrt_mul_self
  have hr : Rᴴ = R := hX.inv.posSemidef.posSemidef_sqrt.1
  have hu : IsUnit R := by
    apply (isUnit_pow_iff (two_ne_zero : (2 : ℕ) ≠ 0)).mp
    rw [sq, hs]
    exact hX.inv.isUnit
  have hrx : R * X * R = 1 := by
    apply hu.mul_right_cancel
    rw [Matrix.mul_assoc, hs, X.mul_nonsing_inv_cancel_right _ hX.det_pos.ne'.isUnit, one_mul]
  have hp := hY.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
  rw [hr] at hp
  let U : Matrix d d ℝ := hp.1.eigenvectorUnitary
  have huU : U * Uᴴ = 1 := unitary.coe_mul_star_self hp.1.eigenvectorUnitary
  have huU' : Uᴴ * U = 1 := unitary.coe_star_mul_self hp.1.eigenvectorUnitary
  have hchange (A : Matrix d d ℝ) :
      (R * U)ᵀ * A * (R * U) = Uᴴ * (R * A * R) * U := by
    rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul, hr]
    simp only [Matrix.mul_assoc]
  refine ⟨R * U, hp.1.eigenvalues, ?_, ?_, ?_, hp.eigenvalues_pos, ?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul, hr, ← Matrix.mul_assoc,
      Matrix.mul_assoc R U, huU, Matrix.mul_one, hs]
  · rw [hchange, hrx, Matrix.mul_one, huU']
  · rw [hchange]
    exact hp.1.star_mul_self_mul_eq_diagonal
  · have he := hp.1.det_eq_prod_eigenvalues
    rw [det_mul_right_comm, hs, det_mul, det_nonsing_inv, Ring.inverse_eq_inv, mul_comm,
      ← div_eq_mul_inv] at he
    rw [he]
    exact Real.log_prod _ _ (fun j _ => (hp.eigenvalues_pos j).ne')

/-- Log concavity for a mixture with a distinguished atom at one. -/
theorem mixture {a c : ℝ} (b z : ι → ℝ) (ha : 0 < a) (hc : 0 ≤ c)
    (hb : ∀ i, 0 ≤ b i) (hz : ∀ i, 0 < z i)
    (hs : c + (∑ i, b i) = 1) (hm : c + (∑ i, b i * z i) = a) :
    ∑ i, b i * Real.log (z i) ≤ Real.log a := by
  have hl (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / a + (Real.log a - 1) := by
    have H := Real.log_le_sub_one_of_pos (div_pos hx ha)
    rw [Real.log_div hx.ne' ha.ne'] at H
    linarith only [H]
  have h (i : ι) : b i * Real.log (z i) ≤
      b i * z i / a + b i * (Real.log a - 1) := by
    rw [mul_div_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hl _ (hz i)) (hb i)
  have hc' := mul_le_mul_of_nonneg_left (hl 1 one_pos) hc
  rw [Real.log_one, mul_zero, mul_add, ← mul_div_assoc, mul_one] at hc'
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul] at H
  refine H.trans ?_
  calc
    _ ≤ (c / a + c * (Real.log a - 1)) + ((∑ i, b i * z i) / a +
        (∑ i, b i) * (Real.log a - 1)) := le_add_of_nonneg_left hc'
    _ = (c + (∑ i, b i * z i)) / a + (c + (∑ i, b i)) * (Real.log a - 1) := by ring
    _ = _ := by rw [hm, hs, div_self ha.ne']; ring

theorem gram_diag {κ : Type*} (l : d → ℝ) (B : Matrix ι d ℝ) (Q : Matrix d κ ℝ) (j : κ) :
    (Qᵀ * gram l B * Q) j j = (∑ k, l k * (Q k j)^2) + ∑ i, ((B * Q) i j)^2 := by
  have hh : Qᵀ * (Bᵀ * B) * Q = (B * Q)ᵀ * (B * Q) := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [gram, Matrix.mul_add, Matrix.add_mul, hh, Matrix.add_apply]
  congr 1
  · rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_diagonal, transpose_apply]
    ring
  · rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [transpose_apply, sq]

/-- Diagonal of the row leverage matrix. -/
def score (l : d → ℝ) (B : Matrix ι d ℝ) (i : ι) : ℝ :=
  (B * (gram l B)⁻¹ * Bᵀ) i i

theorem score_eq {l : d → ℝ} {B : Matrix ι d ℝ} {Q : Matrix d d ℝ}
    (hQ : Q * Qᵀ = (gram l B)⁻¹) (i : ι) :
    score l B i = ∑ j, ((B * Q) i j)^2 := by
  have h : B * (gram l B)⁻¹ * Bᵀ = (B * Q) * (B * Q)ᵀ := by
    rw [← hQ, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [score, h, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [transpose_apply, sq]

theorem basis_budget {l : d → ℝ} {B : Matrix ι d ℝ} {Q : Matrix d d ℝ}
    (hQ : Qᵀ * gram l B * Q = 1) (j : d) :
    (∑ k, l k * (Q k j)^2) + ∑ i, ((B * Q) i j)^2 = 1 := by
  rw [← gram_diag, hQ, Matrix.one_apply_eq]

/-- Row rescaling by factors r gives at least the first-order gain in
log determinant. This includes rectangular matrices and empty row lists. -/
theorem rescale_support {l : d → ℝ} (hl : ∀ j, 0 < l j)
    (B : Matrix ι d ℝ) (r : ι → ℝ) (hr : ∀ i, 0 < r i) [DecidableEq ι] :
    (∑ i, score l B i * Real.log (r i)) ≤
      Real.log ((gram l (diagonal r * B)).det / (gram l B).det) / 2 := by
  obtain ⟨Q, v, hinv, hI, hv, hpos, hdet⟩ :=
    simultaneous (gram_pos hl B) (gram_pos hl (diagonal r * B))
  have h (j : d) : (∑ i, ((B * Q) i j)^2 * Real.log ((r i)^2)) ≤ Real.log (v j) := by
    refine mixture (c := ∑ k, l k * (Q k j)^2) (fun i => ((B * Q) i j)^2)
      (fun i => (r i)^2) (hpos j)
      (Finset.sum_nonneg fun k _ => mul_nonneg (hl k).le (sq_nonneg _))
      (fun i => sq_nonneg _) (fun i => pow_pos (hr i) _) (basis_budget hI j) ?_
    have he := (gram_diag l (diagonal r * B) Q j).symm
    rw [hv, diagonal_apply_eq, Matrix.mul_assoc] at he
    simpa only [diagonal_mul, mul_pow, mul_comm ((B * Q) _ j ^ 2)] using he
  have H := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_comm] at H
  simp_rw [← Finset.sum_mul, ← score_eq hinv, Real.log_pow, Nat.cast_ofNat] at H
  rw [hdet]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [Finset.sum_mul]
  refine le_trans (le_of_eq ?_) H
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Raw affine normals divided by positive row slacks. -/
def slackRows (A : Matrix ι d ℝ) (r : ι → ℝ) : Matrix ι d ℝ :=
  Matrix.of (fun i j => A i j / r i)

def volume (l : d → ℝ) (B : Matrix ι d ℝ) : ℝ :=
  Real.log ((gram l B).det / (diagonal l).det) / 2

/-- Precisely V(l) + σ(l) · (u - l) ≤ V(u), with l = -log r and u = -log s.
The proof does not require the slacks to be close to one another. -/
theorem reference_support {l : d → ℝ} (hl : ∀ j, 0 < l j)
    (A : Matrix ι d ℝ) (r s : ι → ℝ) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    volume l (slackRows A r) +
      (∑ i, score l (slackRows A r) i * (-Real.log (s i) - -Real.log (r i))) ≤
        volume l (slackRows A s) := by
  classical
  have h := rescale_support hl (slackRows A r) (fun i => r i / s i)
    (fun i => div_pos (hr i) (hs i))
  have hB : diagonal (fun i => r i / s i) * slackRows A r = slackRows A s := by
    ext i j
    rw [diagonal_mul]
    simp only [slackRows, of_apply]
    have hri := hr i
    have hsi := hs i
    field_simp
    ring
  have hlog (i : ι) : Real.log (r i / s i) = -Real.log (s i) - -Real.log (r i) := by
    rw [Real.log_div (hr i).ne' (hs i).ne']
    ring
  simp_rw [hlog] at h
  have hds := (gram_pos hl (slackRows A s)).det_pos.ne'
  have hdr := (gram_pos hl (slackRows A r)).det_pos.ne'
  have hdl := (PosDef.diagonal hl).det_pos.ne'
  rw [hB, Real.log_div hds hdr] at h
  rw [volume, volume, Real.log_div hdr hdl, Real.log_div hds hdl]
  linarith only [h]

theorem total_score {l : d → ℝ} (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) :
    ∑ i, score l B i ≤ (Fintype.card d : ℝ) := by
  obtain ⟨Q, _, hinv, hI, _⟩ := simultaneous (gram_pos hl B) (gram_pos hl B)
  simp_rw [score_eq hinv]
  rw [Finset.sum_comm]
  have h (j : d) : (∑ i, ((B * Q) i j)^2) ≤ 1 :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hl k).le (sq_nonneg (Q k j)))).trans_eq (basis_budget hI j)
  simpa only [Finset.sum_const, nsmul_one, Finset.card_univ] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

/-- The nonnegative ridge term accounts exactly for the difference between
a score and the squared norm of the corresponding row of the projection. -/
theorem projection_row {l : d → ℝ} (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (i : ι) :
    (∑ j, ((B * (gram l B)⁻¹ * Bᵀ) i j)^2) ≤ score l B i ∧
      0 ≤ score l B i ∧ score l B i ≤ 1 := by
  let X := gram l B
  let Z := X⁻¹ * Bᵀ
  let P := B * X⁻¹ * Bᵀ
  have hX : X.PosDef := gram_pos hl B
  have hinv : X⁻¹ᵀ = X⁻¹ := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hX.inv.1
  have hZ : Zᵀ = B * X⁻¹ := by rw [show Z = X⁻¹ * Bᵀ from rfl, transpose_mul,
    transpose_transpose, hinv]
  have hP : Pᵀ = P := by
    unfold P
    rw [transpose_mul, transpose_mul, transpose_transpose, hinv, ← Matrix.mul_assoc]
  have he : Zᵀ * X * Z = P := by
    rw [hZ, Matrix.mul_assoc]
    have hXZ : X * Z = Bᵀ := X.mul_nonsing_inv_cancel_left Bᵀ hX.det_pos.ne'.isUnit
    rw [hXZ]
  have hBZ : B * Z = P := (Matrix.mul_assoc _ _ _).symm
  have hrow (j : ι) : (B * Z) j i = P i j := by
    rw [hBZ, ← transpose_apply P i j, hP]
  have h := gram_diag l B Z i
  rw [he] at h
  simp_rw [hrow] at h
  have hp : (∑ j, (P i j)^2) ≤ P i i :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hl k).le (sq_nonneg (Z k i)))).trans_eq h.symm
  have hsq : (P i i)^2 ≤ P i i := by
    classical
    exact (Finset.single_le_sum (f := fun j => (P i j)^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hp
  refine ⟨hp, (sq_nonneg _).trans hsq, ?_⟩
  change P i i ≤ 1
  nlinarith only [hsq]

end Feasibility.Determinant
