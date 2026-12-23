import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Information estimates for the randomized lower bound.  The reference law
may include common side information, so only the total probability cap
under that law is required.
-/

open MeasureTheory Real
namespace Feasibility.RandomInfo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem tilt {x : ℝ} (t : ℝ) (hx : 0 ≤ x) :
    t*x ≤ x*log x - x + exp t := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simpa using (exp_pos t).le
  have ha := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos (exp_pos t) h)) h.le
  rw [log_div (exp_pos t).ne' h.ne', log_exp, sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at ha
  linarith

/-- Event change of measure for an arbitrary likelihood ratio. For a joint
density over the product of the marginals, the integral is mutual information.
The proof also covers zero density anywhere, including on the entire event. -/
theorem event [IsProbabilityMeasure μ] {p : Ω → ℝ} {S : Set Ω} {v : ℝ}
    (hp : Integrable p μ) (hn : ∀ᵐ x ∂μ, 0 ≤ p x) (h1 : ∫ x, p x ∂μ = 1)
    (hi : Integrable (fun x => p x * log (p x)) μ)
    (hS : MeasurableSet S) (hv : 0 < v) (hv' : v < 1) (hm : μ.real S ≤ v) :
    (∫ x in S, p x ∂μ) ≤ ((∫ x, p x * log (p x) ∂μ) + log 2) / log (1/v) := by
  have hc : Integrable (fun _ : Ω => (1:ℝ)/2) μ := integrable_const _
  have hs : Integrable (S.indicator (fun _ : Ω => (1/v)/2)) μ :=
    (integrable_const _).indicator hS
  have hu := (hp.indicator hS).const_mul (log (1/v))
  have hw := hp.const_mul (log 2)
  have he : (fun x => log (1/v) * S.indicator p x - log 2 * p x) ≤ᵐ[μ]
      (fun x => p x * log (p x) - p x +
        (1/2 + S.indicator (fun _ => (1/v)/2) x)) := by
    filter_upwards [hn] with x hx
    by_cases h : x ∈ S
    · simp only [Set.indicator_of_mem h]
      have ht := tilt (log (1/v) - log 2) hx
      rw [exp_sub, exp_log (by positivity), exp_log (by norm_num)] at ht
      linarith
    · simp only [Set.indicator_of_not_mem h]
      have ht := tilt (-log 2) hx
      rw [exp_neg, exp_log (by norm_num)] at ht
      linarith
  have hf : Integrable (fun x => p x * log (p x) - p x) μ := hi.sub hp
  have hg : Integrable (fun x => 1/2 + S.indicator (fun _ => (1/v)/2) x) μ := hc.add hs
  have ht := integral_mono_ae (hu.sub hw) ((hi.sub hp).add (hc.add hs)) he
  simp only [Pi.sub_apply, Pi.add_apply] at ht
  rw [integral_sub hu hw, integral_const_mul, integral_const_mul, integral_indicator hS,
    integral_add hf hg, integral_sub hi hp, integral_add hc hs,
    integral_indicator_const _ hS, integral_const, h1, show μ.real Set.univ = 1 by simp [measureReal_def], one_smul,
    smul_eq_mul] at ht
  have hvv : μ.real S * ((1/v)/2) ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (1/v)/2)).trans_eq ?_
    field_simp
  apply (le_div_iff₀ (log_pos ((one_lt_div hv).mpr hv'))).mpr
  linarith

end Feasibility.RandomInfo
