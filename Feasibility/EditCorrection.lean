import Feasibility.EditScale

/-!
# Reference correction on the full fixed-point potential

For either sign the selected row must maximize the signed log error.
The estimates apply when the maximum is shared by several rows.
-/
noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {l : d → ℝ}

theorem psi_even (x : ℝ) : Progress.psi (-x) = Progress.psi x := by
  rw [Progress.psi,neg_div,Real.cosh_neg,Progress.psi]

theorem eta_nn : 0 ≤ η := le_trans (by norm_num [w,c]) eta_bound.1

theorem discrepancy_gain {E : ℝ} (hE : h₀ ≤ E) :
    gain .correction + w*η ≤ c/4 * (Progress.psi E - Progress.psi (E-η)) := by
  have H := increase eta_nn
    (f := fun t => -Progress.psi (E-t)) (f' := fun t => -(Progress.slope (E-t)*(-1)))
    (b := fun t => -Progress.psi E + (1/250)*t) (b' := fun _ => 1/250)
    (by
      intro t _
      exact ((psi_deriv (E-t)).comp t ((hasDerivAt_id' t).const_sub E)).neg)
    (by
      intro t _
      simpa only [mul_one] using
        (((hasDerivAt_id' t).const_mul (1/250)).const_add (-Progress.psi E)))
    (by simp)
    (by
      intro t ht
      simpa only [mul_neg_one,neg_neg] using
        slope_bound (x := E-t) (by linarith only [hE,ht.2]))
  have h1 : (9*w/10)/250 ≤ Progress.psi E - Progress.psi (E-η) := by
    linarith only [H,eta_bound.1]
  have h2 : gain .correction + w*w ≤ c/4 * ((9*w/10)/250) := by
    norm_num [gain,w,c]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left eta_bound.2 wpos.le) _).trans
    (h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num [c])))

def part (l : d → ℝ) (B : Matrix ι d ℝ) (b : d → ℝ) (e : ι → ℝ) (E : ℝ) :=
  volume l (attach B b) + (∑ i, score l (attach B b) (.inl i) * e i) +
    score l (attach B b) (.inr ()) * E - c/4*Progress.psi E

theorem weighted (D e : ι → ℝ) {Δ E : ℝ} (h0 : ∀ i, 0 ≤ D i)
    (hD : ∑ i, D i ≤ Δ) (hE : h₀ ≤ E) (he : ∀ i, e i ≤ E) :
    ∑ i, D i * e i ≤ Δ * E := by
  have hE0 : 0 ≤ E := le_trans (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 101/100)) hE
  have H := mul_le_mul_of_nonneg_right hD hE0
  rw [Finset.sum_mul] at H
  exact le_trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i) (h0 i))) H

theorem part_gains (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (b : d → ℝ)
    (e : ι → ℝ) {E : ℝ} (hE : h₀ ≤ E) :
    let b' := (1+w) • b
    ((∀ i, e i ≤ E) → part l B b e E + gain .correction ≤ part l B b' e (E-η)) ∧
    ((∀ i, -e i ≤ E) → part l B b' e (-E) + gain .correction ≤ part l B b e (-(E-η))) := by
  obtain ⟨h0,hD,hΔ⟩ := scores_diff hl B b
  obtain ⟨hlo,hhi⟩ := volume_diff hl B b
  have hd := mul_le_mul_of_nonneg_right hΔ eta_nn
  have hg := discrepancy_gain hE
  dsimp only [part]
  constructor
  · intro he
    have H := weighted _ e h0 hD hE he
    simp only [sub_mul,Finset.sum_sub_distrib] at H
    linarith only [H,hg,hlo,hd]
  · intro he
    have H := weighted _ (fun i => -e i) h0 hD hE he
    simp only [mul_neg,sub_mul,Finset.sum_neg_distrib,Finset.sum_sub_distrib] at H
    rw [psi_even,psi_even]
    linarith only [H,hg,hhi,hd]

def fixed (ρ r s : ι → ℝ) (p y Q U A h T : ℝ) :=
  Q + cap U A h + T + (∑ i, Endpoint.row 0 (ρ i) (r i) (s i)) -
    c * Real.log (y/p) - ζ * (Fintype.card ι + (1:ℝ))

theorem potential_part (l : d → ℝ) (B : Matrix ι d ℝ) (a : d → ℝ)
    (ρ r s : ι → ℝ) (p x y Q U A h T : ℝ) :
    potential l (attach B a) (extend ρ p) (extend r x) (extend s y) Q U A h T =
      fixed ρ r s p y Q U A h T +
      part l (slackRows B r) (scaled a x) (fun i => err (r i) (s i)) (err x y) := by
  have he (σ p x y : ℝ) : Endpoint.row σ p x y = Endpoint.row 0 p x y + σ * err x y := by
    unfold Endpoint.row err
    ring
  have hl (σ : ℝ) : Endpoint.row σ p x y =
      σ * err x y - c/4 * Progress.psi (err x y) - c * Real.log (y/p) := by
    unfold Endpoint.row err Progress.psi Endpoint.psi
    ring
  rw [potential,slack_attach,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, extend, Sum.elim_inl, Sum.elim_inr,
    Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one, hl]
  rw [Finset.sum_congr (s₂ := Finset.univ) rfl (fun i _ => he _ (ρ i) (r i) (s i)),
    Finset.sum_add_distrib, fixed, part]
  ring

omit [Fintype d] [DecidableEq d] in
theorem scaled_div (a : d → ℝ) (x k : ℝ) : scaled a (x/k) = k • scaled a x := by
  rw [scaled,scaled,inv_div,div_eq_mul_inv,MulAction.mul_smul]

theorem correction_gain (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (a : d → ℝ)
    (ρ r s : ι → ℝ) (p x y Q U A h T : ℝ) (hx : 0 < x)
    (hE : h₀ ≤ |err x y|) (he : ∀ i, |err (r i) (s i)| ≤ |err x y|) :
    let x' := if 0 ≤ err x y then x/(1+w) else x*(1+w)
    potential l (attach B a) (extend ρ p) (extend r x) (extend s y) Q U A h T +
      gain .correction ≤
      potential l (attach B a) (extend ρ p) (extend r x') (extend s y) Q U A h T := by
  have hk : 0 < 1+w := add_pos one_pos wpos
  dsimp only
  rw [potential_part,potential_part,add_assoc]
  apply add_le_add_left
  let e := fun i => err (r i) (s i)
  split
  · next h =>
      have H := (part_gains hl (slackRows B r) (scaled a x) e hE).1
        (fun i => (le_abs_self _).trans (he i))
      have ht : err (x/(1+w)) y = err x y - η := by
        rw [err,err,Real.log_div hx.ne' hk.ne',η]
        ring
      rw [abs_of_nonneg h] at H
      rw [scaled_div,ht]
      exact H
  · next h =>
      have H := (part_gains hl (slackRows B r) (scaled a (x*(1+w))) e hE).2
        (fun i => (neg_le_abs _).trans (he i))
      have ht : err (x*(1+w)) y = -(-err x y - η) := by
        rw [err,err,Real.log_mul hx.ne' hk.ne',η]
        ring
      rw [abs_of_neg (lt_of_not_ge h),neg_neg,← scaled_div,mul_div_cancel_right₀ _ hk.ne'] at H
      rw [ht]
      exact H

end Feasibility.Edits
