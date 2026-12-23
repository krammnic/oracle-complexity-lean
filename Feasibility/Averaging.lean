import Feasibility.Disclosure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Averaging over arbitrary external random tapes

The tape has any probability law. Each member of a nonempty finite family
has its own measurable success event and integrable query count. At almost
every tape we require a finite disclosure tree representing the conditional
experiment, with one query allowed to test the output. The proof uses
`Tree.run_disclosure` pointwise, then interchanges the finite uniform average
and the tape integral. No measurable selection of trees is needed.
-/

noncomputable section
namespace Feasibility.Disclosure.Tree

open MeasureTheory Finset

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Uniform average over the input family with the external tape fixed. -/
def inputMean (f : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, f i ω) / (Fintype.card ι : ℝ)

theorem integrable_inputMean {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (inputMean f) μ :=
  (integrable_finset_sum univ (fun i _ => hf i)).div_const _

/-- Switching the input average and external expectation. -/
theorem integral_inputMean {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    (∫ ω, inputMean f ω ∂μ) = (∑ i, ∫ ω, f i ω ∂μ) / (Fintype.card ι : ℝ) := by
  unfold inputMean
  rw [integral_div, integral_finset_sum univ (fun i _ => hf i)]

variable [Nonempty ι]

theorem le_integral_inputMean {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    {b : ℝ} (hb : ∀ i, b ≤ ∫ ω, f i ω ∂μ) :
    b ≤ ∫ ω, inputMean f ω ∂μ := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [integral_inputMean hf, le_div_iff₀ hc, mul_comm]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hb i)

theorem integral_inputMean_le {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ)
    {b : ℝ} (hb : ∀ i, (∫ ω, f i ω ∂μ) ≤ b) :
    (∫ ω, inputMean f ω ∂μ) ≤ b := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [integral_inputMean hf, div_le_iff₀ hc, mul_comm]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hb i)

variable [IsProbabilityMeasure μ]

/-- An almost sure representation by valid finite trees suffices. The input
family can include duplicates, as it is indexed by the pre-sampled worlds.
The functions C count ordinary queries before the additional output test. -/
theorem tape_query_lower_bound {m S : ℕ} (hm : 0 < m)
    (A : ι → Set Ω) (C : ι → Ω → ℝ) (Q : ℝ)
    (hA : ∀ i, MeasurableSet (A i))
    (hC : ∀ i, Integrable (C i) μ)
    (hs : ∀ i, 2 / 3 ≤ μ.real (A i))
    (hq : ∀ i, (∫ ω, C i ω ∂μ) ≤ Q)
    (ht : ∀ᵐ ω ∂μ, ∃ t : Tree,
      Run (m := m) (S := S) t false (fun _ => 128 * m) ∧
      inputMean (fun i => (A i).indicator (1 : Ω → ℝ)) ω ≤ t.success ∧
      t.calls false ≤ inputMean C ω + 1) :
    (m : ℝ) * S ≤ 45 * (1 + Q) := by
  let B : ι → Ω → ℝ := fun i => (A i).indicator 1
  have hB : ∀ i, Integrable (B i) μ :=
    fun i => (integrable_const (1 : ℝ)).indicator (hA i)
  have hlo : 2 / 3 ≤ ∫ ω, inputMean B ω ∂μ := by
    refine le_integral_inputMean hB (fun i => ?_)
    unfold B
    rw [integral_indicator_one (hA i)]
    exact hs i
  have hhi := integral_inputMean_le hC hq
  have hpoint : ∀ᵐ ω ∂μ, inputMean B ω * (m : ℝ) * S ≤ 30 * (inputMean C ω + 1) := by
    filter_upwards [ht] with ω hw
    obtain ⟨t, hr, hsucc, hcalls⟩ := hw
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsucc (Nat.cast_nonneg m)) (Nat.cast_nonneg S)).trans
        (run_disclosure hm t (inputMean C ω) hr hcalls)
  have hcost := integrable_inputMean hC
  have hbound := integral_mono_ae
    (((integrable_inputMean hB).mul_const (m : ℝ)).mul_const (S : ℝ))
    ((hcost.add (integrable_const 1)).const_mul (30 : ℝ)) hpoint
  simp only [Pi.add_apply] at hbound
  rw [integral_mul_const, integral_mul_const, integral_const_mul,
    integral_add hcost (integrable_const 1), integral_const] at hbound
  simp [Measure.real] at hbound
  have hsucc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg m)) (Nat.cast_nonneg S)
  linarith

end Feasibility.Disclosure.Tree
