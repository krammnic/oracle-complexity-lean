import Feasibility.Inexact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Appendix G.2. Tails of a batch sum and a finite union of query failures

The input moment estimate is on the total noise Z in a batch. It can be
used for each query separately. No independence across query indices
is needed. The moment estimate itself is an explicit hypothesis.
-/
noncomputable section
namespace Feasibility.Batch
open MeasureTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {σ s D ρ δ : ℝ} {b T : ℕ}

/-- Markov's inequality at the optimal positive parameter s/(2σ²).
A normed group suffices for this step of the argument. -/
theorem tail (Z : Ω → X) (hσ : 0 < σ) (hs : 0 < s)
    (hm : ∀ a : ℝ, 0 < a →
      Integrable (fun ω => Real.cosh (a*‖Z ω‖)) ν ∧
      (∫ ω, Real.cosh (a*‖Z ω‖) ∂ν) ≤ Real.exp (b*(a^2*σ^2))) :
    ν.real {ω | b*s ≤ ‖Z ω‖} ≤ 2*Real.exp (-(b:ℝ)*s^2/(4*σ^2)) := by
  let a := s/(2*σ^2)
  let c := Real.exp (a*(b*s))/2
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨hint,hbound⟩ := hm a ha
  have hp := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => (Real.cosh_pos (a*‖Z ω‖)).le)) hint c
  have hi : {ω | b*s ≤ ‖Z ω‖} ⊆ {ω | c ≤ Real.cosh (a*‖Z ω‖)} := by
    intro ω hω
    change b*s ≤ ‖Z ω‖ at hω
    change Real.exp (a*(b*s))/2 ≤ Real.cosh (a*‖Z ω‖)
    rw [Real.cosh_eq]
    exact div_le_div_of_nonneg_right
      ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ha.le)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)) (by norm_num)
  refine (measureReal_mono hi).trans ?_
  apply le_of_mul_le_mul_left _ hc
  refine (hp.trans hbound).trans_eq ?_
  unfold c
  rw [show ∀ x y : ℝ, x/2*(2*y) = x*y by intros; ring,← Real.exp_add]
  congr 1
  unfold a
  field_simp
  ring

/-- At the specified batch size, the chance that any of T queries fails
the vector tolerance is at most ρ, even for dependent query histories. -/
theorem union_bound (Z : Fin T → Ω → X)
    (hT : 0 < T) (hρ : 0 < ρ) (hd : 0 < D) (hσ : 0 < σ) (hδ : 0 < δ)
    (hb : 64 * σ^2 * D^2 / δ^2 * Real.log (2*T/ρ) ≤ b)
    (hm : ∀ i, ∀ a : ℝ, 0 < a →
      Integrable (fun ω => Real.cosh (a*‖Z i ω‖)) ν ∧
      (∫ ω, Real.cosh (a*‖Z i ω‖) ∂ν) ≤ Real.exp (b*(a^2*σ^2))) :
    ν.real (⋃ i, {ω | b*(δ/(4*D)) ≤ ‖Z i ω‖}) ≤ ρ := by
  have hi (i : Fin T) : ν.real {ω | b*(δ/(4*D)) ≤ ‖Z i ω‖} ≤ ρ/T :=
    (tail (Z i) hσ (by positivity : 0 < δ/(4*D)) (hm i)).trans
      (Inexact.batch_size hT hρ hd hσ hδ hb)
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity)]

end Feasibility.Batch
