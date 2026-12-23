import Feasibility.DeterminantSupport
import Feasibility.Progress

/-!
# Recentring in a fixed metric

Simultaneous diagonalization of the metric and the averaged Hessian
constructs the spectral coordinates needed by Progress.spectral_contraction.
This leaves the averaged-Hessian bounds and the gradient update identity,
rather than an assumed eigenbasis, as the local hypotheses.
-/

noncomputable section
namespace Feasibility.Determinant

open Matrix Progress
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Fixed-metric dual norm of a gradient. -/
def dual (M : Matrix d d ℝ) (g : d → ℝ) : ℝ := Real.sqrt (g ⬝ᵥ M⁻¹ *ᵥ g)

theorem dual_coords {M Q : Matrix d d ℝ} (hQ : Q * Qᵀ = M⁻¹) (g : d → ℝ) :
    (dual M g)^2 = ∑ i, ((Qᵀ *ᵥ g) i)^2 := by
  have he : g ⬝ᵥ M⁻¹ *ᵥ g = ∑ i, ((Qᵀ *ᵥ g) i)^2 := by
    rw [← hQ, ← mulVec_mulVec, dotProduct_mulVec g Q, ← mulVec_transpose]
    simp only [dotProduct, sq]
  rw [dual, he, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

omit [DecidableEq d] in
theorem diag_congruence (Q H : Matrix d d ℝ) (j : d) :
    (Qᵀ * H * Q) j j = (fun i => Q i j) ⬝ᵥ H *ᵥ (fun i => Q i j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [transpose_apply, Matrix.mul_apply]
  rfl

/-- Gradient evolution under the step of length 1/8, expressed in the
coordinates returned by simultaneous diagonalization. -/
theorem step_coords {M H Q : Matrix d d ℝ} {l : d → ℝ} {g g' : d → ℝ}
    (hQ : Q * Qᵀ = M⁻¹) (hH : Qᵀ * H * Q = diagonal l)
    (hstep : g' = g - (1/8 : ℝ) • (H *ᵥ M⁻¹ *ᵥ g)) (i : d) :
    (Qᵀ *ᵥ g') i = (1 - l i / 8) * (Qᵀ *ᵥ g) i := by
  have he : Qᵀ *ᵥ H *ᵥ M⁻¹ *ᵥ g = diagonal l *ᵥ Qᵀ *ᵥ g := by
    rw [← hQ, ← hH]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [hstep, mulVec_sub, mulVec_smul, he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mulVec_diagonal]
  ring

/-- A symmetric averaged Hessian between c/8 M and 8 M contracts the
dual norm. No choice of spectral coordinates is given as data. -/
theorem matrix_contraction {M H : Matrix d d ℝ} {g g' : d → ℝ}
    (hM : M.PosDef) (hH : H.IsHermitian)
    (hlo : ∀ v : d → ℝ, c/8 * (v ⬝ᵥ M *ᵥ v) ≤ v ⬝ᵥ H *ᵥ v)
    (hhi : ∀ v : d → ℝ, v ⬝ᵥ H *ᵥ v ≤ 8 * (v ⬝ᵥ M *ᵥ v))
    (hstep : g' = g - (1/8 : ℝ) • (H *ᵥ M⁻¹ *ᵥ g)) :
    dual M g' ≤ rate * dual M g := by
  have hpos : H.PosDef := by
    refine ⟨hH, fun v hv => ?_⟩
    have hm := hM.2 v hv
    rw [star_trivial] at hm ⊢
    exact (mul_pos (div_pos cpos (by norm_num)) hm).trans_le (hlo v)
  obtain ⟨Q, l, hQ, hI, hl, _⟩ := simultaneous hM hpos
  have hbounds (i : d) : c/8 ≤ l i ∧ l i ≤ 8 := by
    have he := And.intro (hlo (fun j => Q j i)) (hhi (fun j => Q j i))
    rw [← diag_congruence Q H i, ← diag_congruence Q M i,
      hI, hl, diagonal_apply_eq, one_apply_eq, mul_one, mul_one] at he
    exact he
  refine spectral_contraction (Qᵀ *ᵥ g) l (Real.sqrt_nonneg _) (dual_coords hQ g) ?_
    (fun i => (hbounds i).1) (fun i => (hbounds i).2)
  rw [dual_coords hQ g']
  simp_rw [step_coords hQ hl hstep]

omit [DecidableEq d] in
theorem form_nonneg {M : Matrix d d ℝ} (hM : M.PosDef) (x : d → ℝ) :
    0 ≤ x ⬝ᵥ M *ᵥ x := by
  have H := hM.posSemidef.2 x
  rwa [star_trivial] at H

theorem solved {M : Matrix d d ℝ} (hM : M.PosDef) (g : d → ℝ) :
    M *ᵥ M⁻¹ *ᵥ g = g := by
  rw [mulVec_mulVec, M.mul_nonsing_inv hM.det_pos.ne'.isUnit, one_mulVec]

/-- Comparison of dual gradients from a comparison of primal metrics.
Only the quadratic form at the solution vector is needed. -/
theorem dual_compare {M J : Matrix d d ℝ} (hM : M.PosDef) (hJ : J.PosDef)
    (g : d → ℝ) {k : ℝ} (hk : 0 < k)
    (h : ∀ v : d → ℝ, v ⬝ᵥ M *ᵥ v ≤ k^2 * (v ⬝ᵥ J *ᵥ v)) :
    dual J g ≤ k * dual M g := by
  let u := M⁻¹ *ᵥ g
  let v := J⁻¹ *ᵥ g
  have hu : M *ᵥ u = g := solved hM g
  have hv : J *ᵥ v = g := solved hJ g
  have hsym : Mᵀ = M := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.1
  have huv : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ g := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hu, dotProduct_comm]
  have hw := form_nonneg hM (k^2 • u - v)
  rw [mulVec_sub, mulVec_smul, hu, sub_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, huv] at hw
  simp only [smul_eq_mul] at hw
  have hcmp := h v
  rw [hv] at hcmp
  have hx : v ⬝ᵥ g ≤ k^2 * (u ⬝ᵥ g) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
    linarith only [hw, hcmp]
  rw [dotProduct_comm v g, dotProduct_comm u g] at hx
  have hs := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le] at hs
  exact hs

/-- One step has length exactly one eighth of the dual gradient norm. -/
theorem step_length {M : Matrix d d ℝ} (hM : M.PosDef) (g : d → ℝ) :
    let v := (1/8 : ℝ) • (M⁻¹ *ᵥ g)
    Real.sqrt (v ⬝ᵥ M *ᵥ v) = dual M g / 8 := by
  dsimp only
  rw [mulVec_smul, solved hM, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    dotProduct_comm, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  unfold dual
  ring

def primal (M : Matrix d d ℝ) (x : d → ℝ) : ℝ := Real.sqrt (x ⬝ᵥ M *ᵥ x)

theorem dual_pairing {M : Matrix d d ℝ} (hM : M.PosDef) (x g : d → ℝ) :
    -(x ⬝ᵥ g) ≤ dual M g * primal M x := by
  obtain ⟨B, _, hB, _⟩ := simultaneous hM hM
  have H (v w : d → ℝ) :
      (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ w) = v ⬝ᵥ M⁻¹ *ᵥ w := by
    rw [← hB, ← mulVec_mulVec, dotProduct_mulVec v B, ← mulVec_transpose]
  have hid (y : d → ℝ) : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ M *ᵥ x) = y ⬝ᵥ x := by
    rw [H, mulVec_mulVec, M.nonsing_inv_mul hM.det_pos.ne'.isUnit, one_mulVec]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (-(Bᵀ *ᵥ g)) (Bᵀ *ᵥ M *ᵥ x)
  simp only [sq] at hc
  change -(Bᵀ *ᵥ g) ⬝ᵥ (Bᵀ *ᵥ M *ᵥ x) ≤
    Real.sqrt (-(Bᵀ *ᵥ g) ⬝ᵥ -(Bᵀ *ᵥ g)) *
      Real.sqrt ((Bᵀ *ᵥ M *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ M *ᵥ x)) at hc
  rw [neg_dotProduct_neg, neg_dotProduct, hid, hid, H, dotProduct_comm g x,
    dotProduct_comm (M *ᵥ x) x] at hc
  exact hc

theorem step_distance {M : Matrix d d ℝ} (hM : M.PosDef) (x g : d → ℝ) :
    primal M (x - (1/8 : ℝ) • (M⁻¹ *ᵥ g)) ≤ primal M x + dual M g / 8 := by
  have hsym : Mᵀ = M := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.1
  have he : (M⁻¹ *ᵥ g) ⬝ᵥ M *ᵥ x = x ⬝ᵥ g := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, solved hM, dotProduct_comm]
  have h := dual_pairing hM x g
  unfold primal dual at h ⊢
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [mulVec_sub, mulVec_smul, solved hM, sub_dotProduct, smul_dotProduct,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, he,
    dotProduct_comm (M⁻¹ *ᵥ g) g]
  simp only [smul_eq_mul]
  linarith only [h, Real.sq_sqrt (form_nonneg hM x), Real.sq_sqrt (form_nonneg hM.inv g)]

def travel (M : Matrix d d ℝ) (G : ℕ → d → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, dual M (G i) / 8

theorem travel_bound {M : Matrix d d ℝ} (hM : M.PosDef) (X G : ℕ → d → ℝ)
    {N : ℕ} (h0 : X 0 = 0)
    (hx : ∀ i < N, X (i+1) = X i - (1/8 : ℝ) • (M⁻¹ *ᵥ G i)) :
    primal M (X N) ≤ travel M G N := by
  induction N with
  | zero => simp [h0, primal, travel]
  | succ n ih =>
    rw [hx n (Nat.lt_succ_self _), travel, Finset.sum_range_succ]
    exact (step_distance hM _ _).trans
      (add_le_add_right (ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))) _)

/-- The fixed inner count works for every dimension and all four edits.
X gives displacements from the old center. K and J are the current
metrics just after editing and after the inner loop respectively.
The hypothesized averaged Hessian is needed only for a local segment. -/
theorem matrix_recenter :
    ∃ N : ℕ, ∀ (e : Edit) (M K J : Matrix d d ℝ) (X G : ℕ → d → ℝ)
      (before edited after : ℝ),
      M.PosDef → K.PosDef → J.PosDef →
      (∀ v : d → ℝ, v ⬝ᵥ K *ᵥ v ≤ 2 * (v ⬝ᵥ M *ᵥ v)) →
      (∀ v : d → ℝ, v ⬝ᵥ M *ᵥ v ≤ 4 * (v ⬝ᵥ J *ᵥ v)) →
      X 0 = 0 → dual K (G 0) ≤ 2*ξ + perturbation e →
      (∀ i < N, X (i+1) = X i - (1/8 : ℝ) • (M⁻¹ *ᵥ G i)) →
      (∀ i < N, 2 * travel M G (i+1) ≤ 1/100 →
        ∃ H : Matrix d d ℝ, H.IsHermitian ∧
        (∀ v : d → ℝ, c/8 * (v ⬝ᵥ M *ᵥ v) ≤ v ⬝ᵥ H *ᵥ v) ∧
        (∀ v : d → ℝ, v ⬝ᵥ H *ᵥ v ≤ 8 * (v ⬝ᵥ M *ᵥ v)) ∧
        G (i+1) = G i - (1/8 : ℝ) • (H *ᵥ M⁻¹ *ᵥ G i)) →
      before + gain e ≤ edited → edited + X N ⬝ᵥ G 0 ≤ after →
      primal K (X N) < 1/1000 ∧ dual J (G N) ≤ ξ ∧ before + α ≤ after := by
  obtain ⟨N,hN⟩ := fixed_steps
  refine ⟨N,?_⟩
  intro e M K J X G before edited after hM hK hJ hk hj h0 hgrad hx hlocal he ha
  have ht := travel_bound hM X G h0 hx
  have hg (i : ℕ) : 0 ≤ dual M (G i) := Real.sqrt_nonneg _
  refine recenter e (fun i => dual M (G i)) (travel M G) hN hg (by simp [travel])
    ?_ ?_ ?_ ?_ ?_ he ?_
  · refine (dual_compare hK hM (G 0) (show (0 : ℝ) < 3/2 by norm_num) ?_).trans
      (mul_le_mul_of_nonneg_left hgrad (by norm_num))
    intro v
    linarith only [hk v, form_nonneg hM v]
  · intro i _
    simp only [travel, Finset.sum_range_succ, le_refl]
  · intro i hi hl
    obtain ⟨H,hH,hlo,hhi,hstep⟩ := hlocal i hi hl
    exact matrix_contraction hM hH hlo hhi hstep
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2))
    unfold primal
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (form_nonneg hM _)]
    linarith only [hk (X N), form_nonneg hM (X N)]
  · exact dual_compare hM hJ _ (by norm_num : (0 : ℝ) < 2)
      (by intro v; norm_num; exact hj v)
  · linarith only [ha, dual_pairing hM (X N) (G 0), mul_le_mul_of_nonneg_left ht (hg 0)]

end Feasibility.Determinant
