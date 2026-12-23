import Feasibility.EditCorrection

/-! # Current metric versus the reference Gram matrix -/

noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {l : d → ℝ} {M : Matrix d d ℝ}

def capRow (z : d → ℝ) (A h : ℝ) := Real.sqrt (1 / h^2 + 2*A / h^3) • z

theorem form (l : d → ℝ) (N : Matrix ι d ℝ) (s : ι → ℝ) (z : d → ℝ) (A h : ℝ)
    (v : d → ℝ) :
    v ⬝ᵥ metric l N s z A h *ᵥ v = ridgeSq l v + (∑ i, ((slackRows N s *ᵥ v) i)^2) +
      (capRow z A h ⬝ᵥ v)^2 := by
  rw [metric, gram_form, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), ← add_assoc]
  rfl

theorem form_attach (l : d → ℝ) (N : Matrix ι d ℝ) (a : d → ℝ)
    (s : ι → ℝ) (y : ℝ) (z : d → ℝ) (A h : ℝ) (v : d → ℝ) :
    v ⬝ᵥ metric l (attach N a) (extend s y) z A h *ᵥ v =
      v ⬝ᵥ metric l N s z A h *ᵥ v + (scaled a y ⬝ᵥ v)^2 := by
  rw [form, form, slack_attach, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
    ← add_assoc,add_right_comm]
  rfl

theorem row_form (hl : ∀ j, 0 < l j) (N : Matrix ι d ℝ) (s : ι → ℝ)
    (z : d → ℝ) (A h : ℝ) (i : ι) (v : d → ℝ) :
    (slackRows N s i ⬝ᵥ v)^2 ≤ v ⬝ᵥ metric l N s z A h *ᵥ v := by
  rw [form]
  have hr : 0 ≤ ridgeSq l v := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hl j).le (sq_nonneg _)
  have he : ((slackRows N s *ᵥ v) i)^2 ≤ (∑ j, ((slackRows N s *ᵥ v) j)^2) :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact he.trans ((le_add_of_nonneg_left hr).trans (le_add_of_nonneg_right (sq_nonneg _)))

theorem ratio_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (he : err x y ≤ h₀) :
    x / y ≤ 101 / 100 := by
  have H := Real.exp_le_exp.mpr he
  rwa [err,Real.exp_sub,Real.exp_log hx,Real.exp_log hy,h₀,Real.exp_log (by norm_num)] at H

theorem ref_compare (hl : ∀ j, 0 < l j) (N : Matrix ι d ℝ) (r s : ι → ℝ)
    (z : d → ℝ) (A h : ℝ) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (he : ∀ i, -h₀ ≤ err (r i) (s i)) (v : d → ℝ) :
    v ⬝ᵥ gram l (slackRows N r) *ᵥ v ≤ (101/100)^2 * (v ⬝ᵥ metric l N s z A h *ᵥ v) := by
  have h1 (i : ι) : ((slackRows N r *ᵥ v) i)^2 ≤
      (101/100)^2 * ((slackRows N s *ᵥ v) i)^2 := by
    have H := ratio_le (hs i) (hr i) (by unfold err; have := he i; unfold err at this; linarith)
    have hid : slackRows N r i = (s i / r i) • slackRows N s i := by
      funext j
      simp only [slackRows,of_apply,Pi.smul_apply,smul_eq_mul]
      have := hs i
      have := hr i
      field_simp; ring
    change (slackRows N r i ⬝ᵥ v)^2 ≤ _
    rw [hid,smul_dotProduct,smul_eq_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_pos (hs i) (hr i)).le H 2) (sq_nonneg _)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
  rw [← Finset.mul_sum] at H
  have h0 : 0 ≤ ridgeSq l v := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hl j).le (sq_nonneg _)
  rw [gram_form,form]
  linarith only [h0,H,sq_nonneg (capRow z A h ⬝ᵥ v)]

theorem inserted_dual (hl : ∀ j, 0 < l j) (N : Matrix ι d ℝ) {a : d → ℝ}
    (ha : a ≠ 0) (r s : ι → ℝ) (z : d → ℝ) (A h : ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (he : ∀ i, -h₀ ≤ err (r i) (s i)) :
    let p := shift (gram l (slackRows N r)) a
    dual (metric l (attach N a) (extend s p) z A h) (scaled a p) ≤ 101/100 * Real.sqrt w := by
  let p := shift (gram l (slackRows N r)) a
  let K := metric l (attach N a) (extend s p) z A h
  have hm := gram_pos hl (slackRows N r)
  have hk : K.PosDef := gram_pos hl _
  have hid : dual (gram l (slackRows N r)) (scaled a p) = Real.sqrt w :=
    congrArg Real.sqrt (shift_normalizes hm ha)
  dsimp only
  rw [← hid]
  apply dual_compare hm hk _ (by norm_num)
  intro v
  have H := ref_compare hl N r s z A h hr hs he v
  rw [form_attach]
  linarith only [H,sq_nonneg (scaled a p ⬝ᵥ v)]

theorem small_frac {q : ℝ} (hq : 0 ≤ q) (hb : frac q ≤ β) : Real.sqrt q ≤ 1/2 := by
  apply Real.sqrt_le_iff.mpr
  rw [frac, div_le_iff₀ (by positivity)] at hb
  norm_num [β,w,c] at hb
  exact ⟨by norm_num,by linarith only [hb]⟩

theorem deleted_dual (hl : ∀ j, 0 < l j) (N : Matrix ι d ℝ) (a : d → ℝ)
    (r s : ι → ℝ) (z : d → ℝ) (A h : ℝ) {x y : ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (he : ∀ i, -h₀ ≤ err (r i) (s i))
    (hx : 0 < x) (hy : 0 < y) (he' : err x y ≤ h₀)
    (hsmall : score l (slackRows (attach N a) (extend r x)) (.inr ()) ≤ β) :
    dual (metric l N s z A h) (scaled a y) ≤ 1 := by
  have hm := gram_pos hl (slackRows N r)
  have hk : (metric l N s z A h).PosDef := gram_pos hl _
  have H := dual_compare hm hk (scaled a x) (by norm_num) (ref_compare hl N r s z A h hr hs he)
  rw [slack_attach,new_score hl] at hsmall
  have ht : dual (gram l (slackRows N r)) (scaled a x) ≤ 1/2 :=
    small_frac (quad_nonneg hm _) hsmall
  have hid : scaled a y = (x/y) • scaled a x := by
    rw [scaled,scaled,← MulAction.mul_smul,div_mul_eq_mul_div,mul_inv_cancel₀ hx.ne',one_div]
  have hb : dual (metric l N s z A h) (scaled a x) ≤ 101/100 * (1/2) := by linarith only [H,ht]
  rw [hid]
  change Real.sqrt (quad _ _) ≤ 1
  rw [quad_scale, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_pos hx hy).le]
  have h1 := mul_le_mul (ratio_le hx hy he') hb (Real.sqrt_nonneg _) (by norm_num)
  exact h1.trans (by norm_num)

end Feasibility.Edits
