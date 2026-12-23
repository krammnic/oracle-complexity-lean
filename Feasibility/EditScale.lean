import Feasibility.EditValue

/-!
# Changing one reference slack
The score changes on retained rows have one sign. Their total absolute
change is at most the change of the selected score. A finite difference
support inequality replaces differentiation of the log determinant.
-/
noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {l : d → ℝ}

def factor (p k : ℝ) : ℝ := (k^2 - 1) / ((1+k^2*p)*(1+p))

theorem factor_bounds {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ factor p (1+w) ∧ factor p (1+w) * p ≤ w := by
  let k := 1+w
  have hw := wpos
  have hlo : 1 ≤ k^2 := by norm_num [k,w,c]
  have hhi : k^2 - 1 ≤ 4*w := by norm_num [k,w,c]
  change 0 ≤ factor p k ∧ factor p k * p ≤ w
  unfold factor
  refine ⟨div_nonneg (sub_nonneg.mpr hlo) (by positivity),?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h1 : 1+p ≤ 1+k^2*p := by linarith only [mul_le_mul_of_nonneg_right hlo hp]
  have h2 : 4*p ≤ (1+k^2*p)*(1+p) := by
    nlinarith only [sq_nonneg (p-1),mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1+p)]
  linarith only [mul_le_mul_of_nonneg_right hhi hp, mul_le_mul_of_nonneg_left h2 hw.le]

theorem frac_diff {p : ℝ} (hp : 0 ≤ p) (k : ℝ) :
    frac (k^2*p) - frac p = factor p k * p := by
  unfold frac factor
  field_simp
  ring

theorem drop_diff (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ) (k : ℝ) (i : ι) :
    drop l B (k • b) i - drop l B b i = factor (quad (gram l B) b) k * (cross l B b i)^2 := by
  have hp := quad_nonneg (gram_pos hl B) b
  have he : cross l B (k • b) i = k * cross l B b i := by
    rw [cross,cross,mulVec_smul,dotProduct_smul,smul_eq_mul]
  unfold drop factor
  rw [he,quad_scale]
  field_simp
  ring

theorem scores_diff (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ) :
    let b' := (1+w) • b
    let Δ := score l (attach B b') (.inr ()) - score l (attach B b) (.inr ())
    let D := fun i => score l (attach B b) (.inl i) - score l (attach B b') (.inl i)
    (∀ i, 0 ≤ D i) ∧ ∑ i, D i ≤ Δ ∧ Δ ≤ w := by
  have hp := quad_nonneg (gram_pos hl B) b
  obtain ⟨h0,h1⟩ := factor_bounds hp
  have hid (i : ι) : score l (attach B b) (.inl i) -
      score l (attach B ((1+w) • b)) (.inl i) =
      factor (quad (gram l B) b) (1+w) * (cross l B b i)^2 := by
    rw [old_score hl, old_score hl, ← drop_diff hl]
    ring
  dsimp only
  simp_rw [hid, new_score hl, quad_scale, frac_diff hp, ← Finset.mul_sum]
  exact ⟨fun i => mul_nonneg h0 (sq_nonneg _),
    mul_le_mul_of_nonneg_left (cross_sum hl B b) h0,h1⟩

theorem scale_support (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ)
    {k : ℝ} (hk : 0 < k) :
    score l (attach B b) (.inr ()) * Real.log k ≤
      volume l (attach B (k • b)) - volume l (attach B b) := by
  classical
  let r : ι ⊕ Unit → ℝ := extend (fun _ => 1) k
  have hr (i : ι ⊕ Unit) : 0 < r i := by cases i <;> simp [r,extend,hk]
  have he : diagonal r * attach B b = attach B (k • b) := by
    ext i j
    rw [diagonal_mul]
    cases i <;> simp [r,extend,attach]
  have H := rescale_support hl (attach B b) r hr
  rw [he, Fintype.sum_sum_type] at H
  simp only [r,extend,Sum.elim_inl,Sum.elim_inr,Real.log_one,mul_zero,
    Finset.sum_const_zero,zero_add,Fintype.sum_unique] at H
  have ht := (gram_pos hl (attach B (k • b))).det_pos.ne'
  have hu := (gram_pos hl (attach B b)).det_pos.ne'
  have hv := (PosDef.diagonal hl).det_pos.ne'
  rw [Real.log_div ht hu] at H
  rw [volume,volume,Real.log_div ht hv,Real.log_div hu hv]
  linarith only [H]

theorem volume_diff (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ) :
    let b' := (1+w) • b
    let V := volume l (attach B b') - volume l (attach B b)
    score l (attach B b) (.inr ()) * η ≤ V ∧ V ≤ score l (attach B b') (.inr ()) * η := by
  have hk : 0 < 1+w := add_pos one_pos wpos
  refine ⟨scale_support hl B b hk,?_⟩
  have H := scale_support hl B ((1+w) • b) (inv_pos.mpr hk)
  rw [inv_smul_smul₀ hk.ne', Real.log_inv, mul_neg] at H
  unfold η
  linarith only [H]

end Feasibility.Edits
