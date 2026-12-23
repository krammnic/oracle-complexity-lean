import Feasibility.EditMetric
import Feasibility.CenterDual

/-! # Exact gradient update and insertion/deletion perturbations -/

noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {l : d → ℝ} {M : Matrix d d ℝ}

theorem dual_neg (M : Matrix d d ℝ) (g : d → ℝ) : dual M (-g) = dual M g := by
  rw [dual,mulVec_neg,neg_dotProduct_neg,dual]

theorem dual_sub (hM : M.PosDef) (u v : d → ℝ) :
    dual M (u-v) ≤ dual M u + dual M v := by
  rw [sub_eq_add_neg, ← dual_neg M v]
  exact Center.dual_add hM _ _

theorem dual_rows (hM : M.PosDef) (B : Matrix ι d ℝ) (D : ι → ℝ)
    (hB : ∀ i v, (B i ⬝ᵥ v)^2 ≤ v ⬝ᵥ M *ᵥ v)
    (hD : ∀ i, 0 ≤ D i) : dual M (Bᵀ *ᵥ D) ≤ ∑ i, D i := by
  apply Center.dual_le hM _ (Finset.sum_nonneg fun i _ => hD i)
  intro v
  rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm,dotProduct,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (hB i v)) (hD i)

theorem row_form_more (hl : ∀ j, 0 < l j) (N : Matrix ι d ℝ) (a : d → ℝ)
    (s : ι → ℝ) (y : ℝ) (z : d → ℝ) (A h : ℝ) (i : ι) (v : d → ℝ) :
    (slackRows N s i ⬝ᵥ v)^2 ≤ v ⬝ᵥ metric l (attach N a) (extend s y) z A h *ᵥ v := by
  rw [form_attach]
  exact (row_form hl N s z A h i v).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem grad_attach (hl : ∀ j, 0 < l j) (u z t : d → ℝ) (N : Matrix ι d ℝ)
    (a : d → ℝ) (r s : ι → ℝ) (x y A h : ℝ) :
    let R := slackRows N r
    let b := scaled a x
    gradient l u z t (attach N a) (extend r x) (extend s y) A h =
      gradient l u z t N r s A h + (slackRows N s)ᵀ *ᵥ drop l R b -
        coeff (frac (quad (gram l R) b)) x y • scaled a y := by
  dsimp only
  rw [gradient,gradient,slack_attach,slack_attach]
  have hid (σ D r s : ℝ) : coeff (σ-D) r s = coeff σ r s - D := by unfold coeff; ring
  funext j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
    Fintype.sum_sum_type,Fintype.sum_unique,transpose_apply,extend,Sum.elim_inl,
    Sum.elim_inr,old_score hl,new_score hl,hid,mul_sub,Finset.sum_sub_distrib]
  simp only [attach, of_apply,Sum.elim_inl,Sum.elim_inr]
  ring

theorem coeff_start (σ : ℝ) {x : ℝ} (hx : 0 < x) : coeff σ x x = c + σ := by
  rw [coeff_tanh hx hx]
  simp [add_comm]

theorem insertion_gradient (hl : ∀ j, 0 < l j) (u z t : d → ℝ) (N : Matrix ι d ℝ)
    {a : d → ℝ} (ha : a ≠ 0) (r s : ι → ℝ) (A h : ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (he : ∀ i, -h₀ ≤ err (r i) (s i)) :
    let p := shift (gram l (slackRows N r)) a
    dual (metric l (attach N a) (extend s p) z A h)
      (gradient l u z t (attach N a) (extend r p) (extend s p) A h -
        gradient l u z t N r s A h) ≤ perturbation .insertion := by
  let R := slackRows N r
  let p := shift (gram l R) a
  let b := scaled a p
  let K := metric l (attach N a) (extend s p) z A h
  have hk : K.PosDef := gram_pos hl _
  have hp := shift_pos (gram_pos hl R) ha
  have hw := shift_normalizes (gram_pos hl R) ha
  have H := dual_rows hk (slackRows N s) (drop l R b) (row_form_more hl N a s p z A h)
    (drop_nonneg hl R b)
  have H' := H.trans (drop_sum hl R b)
  have hw' : quad (gram l R) b = w := hw
  rw [hw'] at H'
  have ht : frac w ≤ w := div_le_self wpos.le (le_add_of_nonneg_right wpos.le)
  dsimp only
  rw [grad_attach hl,hw,coeff_start _ hp,sub_right_comm,add_sub_cancel_left]
  refine (dual_sub hk _ _).trans (le_trans (add_le_add (H'.trans ht) ?_) insertion_perturbation)
  have hc : 0 ≤ c + frac w := by norm_num [c,frac,w]
  rw [Center.dual_smul,abs_of_nonneg hc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (inserted_dual hl N ha r s z A h hr hs he) hc

/-- Slope retained from the penalty tangent when the distinguished row leaves. -/
def retain (t a : d → ℝ) (x y : ℝ) := t - coeff 0 x y • scaled a y

theorem deletion_gradient (hl : ∀ j, 0 < l j) (u z t : d → ℝ) (N : Matrix ι d ℝ)
    (a : d → ℝ) (r s : ι → ℝ) (x y A h : ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (he : ∀ i, -h₀ ≤ err (r i) (s i))
    (hx : 0 < x) (hy : 0 < y) (he' : err x y ≤ h₀)
    (hsmall : score l (slackRows (attach N a) (extend r x)) (.inr ()) ≤ β) :
    dual (metric l N s z A h)
      (gradient l u z (retain t a x y) N r s A h -
        gradient l u z t (attach N a) (extend r x) (extend s y) A h) ≤
          perturbation .deletion := by
  let R := slackRows N r
  let b := scaled a x
  let K := metric l N s z A h
  let σ := frac (quad (gram l R) b)
  have hk : K.PosDef := gram_pos hl _
  have ht := deleted_dual hl N a r s z A h hr hs he hx hy he' hsmall
  rw [slack_attach,new_score hl] at hsmall
  have H := dual_rows hk (slackRows N s) (drop l R b) (row_form hl N s z A h)
    (drop_nonneg hl R b)
  have H' := H.trans (drop_sum hl R b)
  have hσ : 0 ≤ σ := (Finset.sum_nonneg (fun i _ => drop_nonneg hl R b i)).trans
    (drop_sum hl R b)
  have hid : gradient l u z (retain t a x y) N r s A h -
        gradient l u z t (attach N a) (extend r x) (extend s y) A h =
      -((slackRows N s)ᵀ *ᵥ drop l R b - σ • scaled a y) := by
    rw [grad_attach hl]
    change _ - (_ + _ - coeff σ x y • _) = _
    unfold retain gradient
    funext j
    simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,coeff]
    ring
  rw [hid,dual_neg]
  refine (dual_sub hk _ _).trans (le_trans (add_le_add H' ?_) (deletion_perturbation hσ hsmall ht))
  rw [Center.dual_smul,abs_of_nonneg hσ]

end Feasibility.Edits
