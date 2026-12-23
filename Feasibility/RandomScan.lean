import Feasibility.RandomInfo
import Mathlib.Analysis.MeanInequalities

/-!
Summing information costs during an adaptive scan. Rejections at different
positions are disjoint, even though the conditional rejection chances need
not have disjoint support. A tangent inequality combines both averaging
steps without requiring the conditional probabilities to be independent.
-/

open MeasureTheory Real Finset
namespace Feasibility.RandomInfo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem tangent {x k t : ℝ} (hx : 0 ≤ x) (hk : 0 < k) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    x ^ (1-t) ≤ k ^ t * ((1-t) * x + t/k) := by
  have ha := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht') ht
    (mul_nonneg hk.le hx) (show (0:ℝ) ≤ 1 by norm_num) (by ring)
  rw [mul_rpow hk.le hx, rpow_sub hk, rpow_one, one_rpow, mul_one, mul_one,
    div_mul_eq_mul_div, div_le_iff₀ (rpow_pos_of_pos hk t)] at ha
  refine le_of_mul_le_mul_left ?_ hk
  apply ha.trans_eq
  field_simp
  ring

/-- The expected information in one scan, given the pointwise information
bound for a fresh test. The functions `q i` are zero at skipped and repeated
tests. Calibration here needs only the law of total expectation. -/
theorem scan {k : ℕ} {C t : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {R : Fin k → Set Ω} (hr : ∀ i, MeasurableSet (R i))
    (hd : Pairwise (Function.onFun Disjoint R)) {q I : Fin k → Ω → ℝ}
    (hi : ∀ i, Integrable (I i) μ) (hq : ∀ i, Integrable (q i) μ)
    (hn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ q i x)
    (hc : ∀ i, (∫ x, q i x ∂μ) = μ.real (R i))
    (h : ∀ i, ∀ᵐ x ∂μ, I i x ≤ C * (q i x)^(1-t)) :
    (∫ x, ∑ i, I i x ∂μ) ≤ C * (k : ℝ)^t := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hu : ∑ i, μ.real (R i) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hd hr]
    exact measureReal_le_one
  have hb (i : Fin k) : (∫ x, I i x ∂μ) ≤
      C * k^t * ((1-t) * μ.real (R i) + t/k) := by
    have hg : Integrable (fun x => (1-t)*q i x + t/k) μ :=
      ((hq i).const_mul _).add (integrable_const _)
    have hle : I i ≤ᵐ[μ] (fun x => C * k^t * ((1-t)*q i x + t/k)) := by
      filter_upwards [hn i, h i] with x hx hx'
      rw [mul_assoc]
      exact hx'.trans (mul_le_mul_of_nonneg_left (tangent hx hk' ht ht') hC)
    have he := integral_mono_ae (hi i) (hg.const_mul _) hle
    rw [integral_const_mul, integral_add ((hq i).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, hc i,
      show μ.real Set.univ = 1 by simp [measureReal_def], one_smul] at he
    exact he
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply (sum_le_sum (fun i _ => hb i)).trans
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hk'.ne']
  have hm := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht')
  exact mul_le_of_le_one_right (mul_nonneg hC (rpow_nonneg hk'.le t)) (by linarith)

theorem scan_constant {k p : ℝ} (hk : 0 < k) (hp : 0 < p) (h : log k ≤ p) :
    k ^ (2/p) ≤ exp 2 := by
  rw [rpow_def_of_pos hk, exp_le_exp, ← mul_div_assoc, div_le_iff₀ hp]
  linarith

end Feasibility.RandomInfo
