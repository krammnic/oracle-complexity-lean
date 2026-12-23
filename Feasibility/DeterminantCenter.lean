import Feasibility.DeterminantEndpoint

/-! # Centering in the current metric and endpoint comparison -/

noncomputable section
namespace Feasibility.Endpoint

open Progress Determinant Matrix
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {U A h h' D Q Q' R T T' : ℝ}

/-- Cauchy-Schwarz for a positive definite metric and its inverse. -/
theorem dual_estimate {J : Matrix d d ℝ} (hJ : J.PosDef) (g v : d → ℝ)
    (hg : g ⬝ᵥ J⁻¹ *ᵥ g ≤ ξ^2) :
    -ξ * Real.sqrt (v ⬝ᵥ J *ᵥ v) ≤ v ⬝ᵥ g := by
  obtain ⟨B, _, hB, _⟩ := simultaneous hJ hJ
  have H (x y : d → ℝ) :
      (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = x ⬝ᵥ J⁻¹ *ᵥ y := by
    rw [← hB, ← mulVec_mulVec, dotProduct_mulVec x B, ← mulVec_transpose]
  have hid (y : d → ℝ) : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ J *ᵥ v) = y ⬝ᵥ v := by
    rw [H, mulVec_mulVec, J.nonsing_inv_mul hJ.det_pos.ne'.isUnit, one_mulVec]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (-(Bᵀ *ᵥ g)) (Bᵀ *ᵥ J *ᵥ v)
  simp only [sq] at hc
  change -(Bᵀ *ᵥ g) ⬝ᵥ (Bᵀ *ᵥ J *ᵥ v) ≤
    Real.sqrt (-(Bᵀ *ᵥ g) ⬝ᵥ -(Bᵀ *ᵥ g)) *
      Real.sqrt ((Bᵀ *ᵥ J *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ J *ᵥ v)) at hc
  rw [neg_dotProduct_neg, neg_dotProduct, hid, hid, H, dotProduct_comm g v,
    dotProduct_comm (J *ᵥ v) v] at hc
  have hξ : 0 ≤ ξ := by norm_num [ξ, c]
  have hs := Real.sqrt_le_sqrt hg
  rw [Real.sqrt_sq hξ] at hs
  linarith only [hc, mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (v ⬝ᵥ J *ᵥ v))]

def ridgeSq (l x : d → ℝ) : ℝ := ∑ j, l j * (x j)^2

/-- z is the signed cap normal, zero for an uncapped problem. -/
def augmented (M : Matrix ι d ℝ) (s : ι → ℝ) (z : d → ℝ) (A h : ℝ) :
    Matrix (ι ⊕ Unit) d ℝ :=
  Matrix.of (Sum.elim (fun i => (slackRows M s) i)
    (fun _ j => Real.sqrt (1 / h^2 + 2*A / h^3) * z j))

def metric (l : d → ℝ) (M : Matrix ι d ℝ) (s : ι → ℝ) (z : d → ℝ) (A h : ℝ) :=
  gram l (augmented M s z A h)

omit [Fintype ι] [DecidableEq d] in
theorem slack_displacement (M : Matrix ι d ℝ) (v : d → ℝ) (s t : ι → ℝ)
    (hs : ∀ i, 0 < s i) (hd : ∀ i, (M *ᵥ v) i = t i - s i) (i : ι) :
    (slackRows M s *ᵥ v) i = rel (s i) (t i) := by
  have h : (slackRows M s *ᵥ v) i = (M *ᵥ v) i / s i := by
    simp only [slackRows, mulVec, of_apply, dotProduct, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, hd, rel, sub_div, div_self (hs i).ne']

theorem gram_form (l v : d → ℝ) (B : Matrix ι d ℝ) :
    v ⬝ᵥ gram l B *ᵥ v = ridgeSq l v + ∑ i, ((B *ᵥ v) i)^2 := by
  rw [gram, add_mulVec, dotProduct_add, ← mulVec_mulVec,
    dotProduct_mulVec v Bᵀ, vecMul_transpose]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [mulVec_diagonal]
    ring
  · simp only [dotProduct, sq]

theorem metric_form (l v z : d → ℝ) (M : Matrix ι d ℝ) (s t : ι → ℝ)
    (hs : ∀ i, 0 < s i) (hd : ∀ i, (M *ᵥ v) i = t i - s i)
    (hA : 0 ≤ A) (hh : 0 < h) (hz : z ⬝ᵥ v = h' - h) :
    v ⬝ᵥ metric l M s z A h *ᵥ v = metricSq s t (ridgeSq l v) A h h' := by
  let k := 1 / h^2 + 2*A / h^3
  have hk : 0 ≤ k := by unfold k; positivity
  have hz' : (augmented M s z A h *ᵥ v) (Sum.inr ()) = Real.sqrt k * (h'-h) := by
    rw [← hz]
    exact smul_dotProduct (Real.sqrt k) z v
  have hs' (i : ι) : (augmented M s z A h *ᵥ v) (Sum.inl i) = rel (s i) (t i) :=
    slack_displacement M v s t hs hd i
  rw [metric, gram_form, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, hs', hz', mul_pow, Real.sq_sqrt hk,
    metricSq, cap_metric_eq hh, k]
  ring

def coeff (σ r s : ℝ) : ℝ := σ + c - c / 4 + c / 2 * s / (r + s)

theorem coeff_tanh {σ r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    coeff σ r s = σ + c - c/4 * Real.tanh ((Real.log r - Real.log s) / 2) := by
  let x := (Real.log r - Real.log s) / 2
  have hh : Real.tanh x = (r - s) / (r + s) := by
    rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_mul_right _ _ (Real.exp_pos x).ne',
      Real.cosh_eq, Real.sinh_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, add_mul, sub_mul,
      ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      show x + x = Real.log r - Real.log s by unfold x; ring, Real.exp_sub,
      Real.exp_log hr, Real.exp_log hs]
    field_simp
  change coeff σ r s = σ + c - c/4 * Real.tanh x
  rw [coeff, hh]
  field_simp
  ring

theorem slope_eq {σ r s t : ℝ} (hr : 0 < r) (hs : 0 < s) :
    slope σ r s t = -(coeff σ r s * rel s t) := by
  unfold slope coeff rel
  field_simp
  ring

/-- x is measured from the regularizer origin. a is the slope of the
accumulated affine term. z is the signed cap normal. -/
def gradient (l x z a : d → ℝ) (M : Matrix ι d ℝ) (r s : ι → ℝ) (A h : ℝ) :=
  (diagonal l *ᵥ x) - ((1 + A/h) / h) • z + a -
    (slackRows M s)ᵀ *ᵥ (fun i => coeff (score l (slackRows M r) i) (r i) (s i))

theorem quadratic_diff (l v x : d → ℝ) :
    v ⬝ᵥ diagonal l *ᵥ x = ridgeSq l (x+v)/2 - ridgeSq l x /2 - ridgeSq l v /2 := by
  simp only [ridgeSq, dotProduct, mulVec_diagonal, Pi.add_apply, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gradient_form (l v x z a : d → ℝ) (M : Matrix ι d ℝ) (r s t : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (hd : ∀ i, (M *ᵥ v) i = t i - s i)
    (hh : 0 < h) (hz : z ⬝ᵥ v = h' - h) (ha : a ⬝ᵥ v = T' - T) :
    v ⬝ᵥ gradient l x z a M r s A h =
      change l M r s t (ridgeSq l x / 2) (ridgeSq l (x + v) / 2) (ridgeSq l v) A h h' T T' := by
  rw [gradient, dotProduct_sub, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v z, hz, dotProduct_comm v a, ha, quadratic_diff,
    dotProduct_mulVec v (slackRows M s)ᵀ, vecMul_transpose]
  have hcap : -((1 + A/h) / h * (h'-h)) = capSlope A h h' := by
    unfold capSlope rel
    field_simp
    ring
  rw [sub_eq_add_neg, sub_eq_add_neg _ ((1+A/h)/h * (h'-h)), hcap, change]
  congr 1
  rw [dotProduct, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [slack_displacement M v s t hs hd i, slope_eq (hr i) (hs i), mul_comm]

/-- Comparison from the actual squared dual norm of the gradient vector.
Neither the comparison determinant inequality nor the scalar directional
centering condition needs to be assumed. The vectors x and x+v are
measured from the origin of the ridge. -/
theorem matrix_endpoint {l : d → ℝ} (hl : ∀ j, 0 < l j)
    (v x z a : d → ℝ) (M : Matrix ι d ℝ) (ρ r s t : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) (hr : ∀ i, 0 < r i)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, ρ i ≤ t i)
    (hU : 0 < U) (hA : 0 ≤ A) (hh : 0 < h) (hh' : 0 < h')
    (hd : ∀ i, (M *ᵥ v) i = t i - s i)
    (hz : z ⬝ᵥ v = h' - h) (ha : a ⬝ᵥ v = T' - T)
    (hcenter : let g := gradient l x z a M r s A h
      g ⬝ᵥ (metric l M s z A h)⁻¹ *ᵥ g ≤ ξ^2)
    (hT : T' ≤ 0) :
    potential l M ρ r s (ridgeSq l x / 2) U A h T ≤
      ridgeSq l (x+v) / 2 + cap U A h' + volume l (slackRows M t) + 4*ξ^2/c := by
  have hJ : (metric l M s z A h).PosDef := gram_pos hl _
  have hg := dual_estimate hJ (gradient l x z a M r s A h) v hcenter
  rw [metric_form l v z M s t hs hd hA hh hz, gradient_form l v x z a M r s t hr hs hd hh hz ha]
    at hg
  have hR : 0 ≤ ridgeSq l v := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hl j).le (sq_nonneg _)
  have hm : 0 ≤ metricSq s t (ridgeSq l v) A h h' :=
    add_nonneg (add_nonneg hR ((sq_nonneg _).trans (cap_metric_lower hh hA h')))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact endpoint_bound hl M ρ r s t hρ hr hs ht hU hA hh hh' hR
    (Real.sqrt_nonneg _) (Real.sq_sqrt hm) hg hT

end Feasibility.Endpoint
