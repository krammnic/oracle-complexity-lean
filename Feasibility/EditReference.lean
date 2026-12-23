import Feasibility.EditGradient

/-! # Gradient changes under reference correction -/

noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {l : d → ℝ} {M : Matrix d d ℝ}

theorem coeff_diff {x y σ σ' : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hσ : 0 ≤ σ' - σ) (hσ' : σ' - σ ≤ w) :
    |coeff σ' (x/(1+w)) y - coeff σ x y| ≤ 2*w := by
  let t := x/(1+w)
  have hw := wpos
  have ht : 0 < t := by unfold t; positivity
  have hh : x - t = w*t := by unfold t; field_simp; ring
  have hid : coeff σ' t y - coeff σ x y =
      σ'-σ + w * (c/2) * (y/(x+y)) * (t/(t+y)) := by
    rw [show w * (c/2) * (y/(x+y)) * (t/(t+y)) = c/2 * y * (w*t)/((x+y)*(t+y)) by field_simp; ring, ← hh]
    unfold coeff
    field_simp
    ring
  have h1 : w * (c/2) * (y/(x+y)) * (t/(t+y)) ≤ w := by
    have hc : 0 ≤ c := cpos.le
    refine (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀
      (le_add_of_nonneg_right hy.le) (by positivity))).trans ?_
    refine (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀
      (le_add_of_nonneg_left hx.le) (by positivity))).trans ?_
    exact mul_le_of_le_one_right hw.le (by norm_num [c])
  have hc := cpos
  rw [hid,abs_of_nonneg (by positivity)]
  linarith only [h1,hσ']

theorem scale_gradient (hl : ∀ j, 0 < l j) (u z t : d → ℝ) (N : Matrix ι d ℝ)
    (a : d → ℝ) (r s : ι → ℝ) (x y A h : ℝ) (hx : 0 < x) (hy : 0 < y) :
    dual (metric l (attach N a) (extend s y) z A h)
      (gradient l u z t (attach N a) (extend r (x/(1+w))) (extend s y) A h -
        gradient l u z t (attach N a) (extend r x) (extend s y) A h) ≤
          perturbation .correction := by
  let R := slackRows N r
  let b := scaled a x
  let b' := (1+w) • b
  let K := metric l (attach N a) (extend s y) z A h
  let D := drop l R b' - drop l R b
  let σ := frac (quad (gram l R) b)
  let σ' := frac (quad (gram l R) b')
  let L := coeff σ' (x/(1+w)) y - coeff σ x y
  have hk : K.PosDef := gram_pos hl _
  have hid : gradient l u z t (attach N a) (extend r (x/(1+w))) (extend s y) A h -
        gradient l u z t (attach N a) (extend r x) (extend s y) A h =
      (slackRows N s)ᵀ *ᵥ D - L • scaled a y := by
    rw [grad_attach hl,grad_attach hl,scaled_div]
    unfold D L
    rw [mulVec_sub, sub_smul]
    abel
  have hscores : (∀ i, 0 ≤ D i) ∧ (∑ i, D i) ≤ σ'-σ ∧ σ'-σ ≤ w := by
    have hid' (i : ι) : score l (attach R b) (.inl i) - score l (attach R b') (.inl i) = D i := by
      rw [old_score hl,old_score hl]
      unfold D
      rw [Pi.sub_apply]
      ring
    have H := scores_diff hl R b
    change (∀ i, 0 ≤ score l (attach R b) (.inl i) - score l (attach R b') (.inl i)) ∧
      (∑ i, (score l (attach R b) (.inl i) - score l (attach R b') (.inl i))) ≤
        score l (attach R b') (.inr ()) - score l (attach R b) (.inr ()) ∧
      score l (attach R b') (.inr ()) - score l (attach R b) (.inr ()) ≤ w at H
    simp only [hid',new_score hl] at H
    exact H
  obtain ⟨h0,h1,h2⟩ := hscores
  have hsum := dual_rows hk (slackRows N s) D (row_form_more hl N a s y z A h) h0
  have hc : |L| ≤ 2*w := coeff_diff hx hy ((Finset.sum_nonneg fun i _ => h0 i).trans h1) h2
  have hr : dual K (scaled a y) ≤ 1 := by
    apply Center.dual_of_row hk
    intro v
    unfold K
    rw [form_attach]
    exact le_add_of_nonneg_left (form_nonneg (gram_pos hl _) v)
  rw [hid]
  refine (dual_sub hk _ _).trans ?_
  rw [Center.dual_smul]
  have ht := (mul_le_of_le_one_right (abs_nonneg L) hr).trans hc
  change _ ≤ 3*w
  linarith only [hsum,h1,h2,ht]

theorem correction_gradient (hl : ∀ j, 0 < l j) (u z t : d → ℝ) (N : Matrix ι d ℝ)
    (a : d → ℝ) (r s : ι → ℝ) (x y A h : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let x' := if 0 ≤ err x y then x/(1+w) else x*(1+w)
    dual (metric l (attach N a) (extend s y) z A h)
      (gradient l u z t (attach N a) (extend r x') (extend s y) A h -
        gradient l u z t (attach N a) (extend r x) (extend s y) A h) ≤
          perturbation .correction := by
  dsimp only
  split
  · exact scale_gradient hl u z t N a r s x y A h hx hy
  · have hk := add_pos one_pos wpos
    have H := scale_gradient hl u z t N a r s (x*(1+w)) y A h (mul_pos hx hk) hy
    rw [mul_div_cancel_right₀ _ hk.ne',← dual_neg,neg_sub] at H
    exact H

end Feasibility.Edits
