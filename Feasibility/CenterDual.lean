import Feasibility.CenterStep

/-! # Dual triangle and a bound for changes of row coefficients -/
noncomputable section
namespace Feasibility.Center
open Matrix Progress Determinant Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {A h b : ℝ} {l : d → ℝ} {M K : Matrix d d ℝ}

theorem dual_le (hK : K.PosDef) (g : d → ℝ) (hb : 0 ≤ b)
    (hu : ∀ v, v ⬝ᵥ g ≤ b*primal K v) : dual K g ≤ b := by
  let v := K⁻¹ *ᵥ g
  have he : primal K v = dual K g := by
    unfold primal dual v
    rw [solved hK, dotProduct_comm]
  have hi : (dual K g)^2 = v ⬝ᵥ g := by
    rw [← he,primal,Real.sq_sqrt (form_nonneg hK v)]
    unfold v
    rw [solved hK]
  have hh := hu v
  rw [← hi,he] at hh
  nlinarith only [hb,hh]

theorem pairing (hK : K.PosDef) (g x : d → ℝ) :
    x ⬝ᵥ g ≤ dual K g * primal K x := by
  have h := dual_pairing hK (-x) g
  unfold primal at h ⊢
  rwa [neg_dotProduct,neg_neg,mulVec_neg,neg_dotProduct_neg] at h

theorem dual_add (hK : K.PosDef) (x y : d → ℝ) :
    dual K (x+y) ≤ dual K x + dual K y := by
  apply dual_le hK _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  intro v
  rw [dotProduct_add,add_mul]
  exact add_le_add (pairing hK x v) (pairing hK y v)

theorem dual_smul (K : Matrix d d ℝ) (x : d → ℝ) (t : ℝ) :
    dual K (t • x) = |t| * dual K x := by
  unfold dual
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem grad_bound (hM : M.PosDef) (hK : K.PosDef) (e : Edit)
    (x y : d → ℝ) (hcomp : ∀ v : d → ℝ, v ⬝ᵥ M *ᵥ v ≤ 4*(v ⬝ᵥ K *ᵥ v))
    (hpre : x ⬝ᵥ M⁻¹ *ᵥ x ≤ ξ^2)
    (hchange : dual K (y-x) ≤ perturbation e) :
    dual K y ≤ 2*ξ + perturbation e := by
  have h := Real.sqrt_le_sqrt hpre
  rw [Real.sqrt_sq (by norm_num [ξ,c] : 0 ≤ ξ)] at h
  have hh := (dual_compare hM hK x (by norm_num : (0:ℝ) < 2)
    (by intro v; norm_num; exact hcomp v)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))
  have ht := dual_add hK x (y-x)
  rw [add_sub_cancel] at ht
  exact ht.trans (add_le_add hh hchange)

theorem dual_slack (hl : ∀ j, 0 < l j) (N : Matrix ι d ℝ) (s : ι → ℝ)
    (z : d → ℝ) (A h : ℝ) (v : ι → ℝ) :
    dual (metric l N s z A h) ((slackRows N s)ᵀ *ᵥ v) ≤ Real.sqrt (∑ i, (v i)^2) := by
  apply dual_le (K := metric l N s z A h) (gram_pos hl _) _ (Real.sqrt_nonneg _)
  intro x
  have hr : 0 ≤ ridgeSq l x := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hl _).le (sq_nonneg _)
  have he : (∑ i, ((slackRows N s *ᵥ x) i)^2) ≤ x ⬝ᵥ metric l N s z A h *ᵥ x := by
    rw [metric,gram_form,Fintype.sum_sum_type]
    exact le_add_of_nonneg_of_le hr
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm]
  exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v (slackRows N s *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _))

/-- The cap-normal contribution is bounded in the augmented metric. -/
theorem dual_cap (hl : ∀ j, 0 < l j) (N : Matrix ι d ℝ) (s : ι → ℝ)
    (z : d → ℝ) (hA : 0 ≤ A) (hh : 0 < h) :
    dual (metric l N s z A h) z ≤ (Real.sqrt (capK A h))⁻¹ := by
  have hk : 0 < capK A h := by unfold capK; positivity
  apply dual_le (K := metric l N s z A h) (gram_pos hl _) _ (by positivity)
  intro x
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity),primal, dotProduct_comm]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt hk.le,metric_raw l z N s x hA hh,mul_comm]
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => mul_nonneg (hl j).le (sq_nonneg _)))
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem dual_of_row (hK : K.PosDef) (u : d → ℝ)
    (hu : ∀ v, (u ⬝ᵥ v)^2 ≤ v ⬝ᵥ K *ᵥ v) : dual K u ≤ 1 := by
  apply dual_le hK _ zero_le_one
  intro v
  rw [one_mul, dotProduct_comm]
  exact Real.le_sqrt_of_sq_le (hu v)

end Feasibility.Center
