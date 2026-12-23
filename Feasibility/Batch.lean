import Feasibility.BatchInduction
import Feasibility.BatchStep
import Feasibility.BatchTail

/-!
# Appendix G.2. Conditional, dimension-free concentration of batches

Each conditional probability law may depend on the query history. Only the
mixture identity for measurable events and the within-batch assumptions
are needed. There is no independence hypothesis between successive calls.
-/
noncomputable section
namespace Feasibility.Batch
open MeasureTheory ProbabilityTheory TopologicalSpace

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {σ s δ D ρ : ℝ} {b T : ℕ}

/-- The assumptions on one batch, for a fixed history. -/
structure Samples (ν : Measure Ω) (Z : ℕ → Ω → X) (b : ℕ) (σ : ℝ) : Prop where
  independent : ∀ j < b, IndepFun (partialSum Z j) (Z j) ν
  noise : ∀ j < b, Noise (ν.map (Z j)) σ

theorem concentration (Z : ℕ → Ω → X) (hZ : ∀ j, Measurable (Z j))
    (hσ : 0 < σ) (hs : 0 < s) (h : Samples ν Z b σ) :
    ν.real {ω | b*s ≤ ‖partialSum Z b ω‖} ≤ 2*Real.exp (-(b:ℝ)*s^2/(4*σ^2)) := by
  apply tail _ hσ hs
  intro a ha
  apply moment_induction Z hZ h.independent
  intro i hi u
  letI : IsProbabilityMeasure (ν.map (Z i)) := isProbabilityMeasure_map (hZ i).aemeasurable
  exact one_step ha hσ (h.noise i hi) u

/-- A distribution of histories together with probability laws conditional
on them. The equality for events is the law of total probability. -/
structure History (ν : Measure Ω) (Z : ℕ → Ω → X) (b : ℕ) (σ : ℝ) where
  law : Ω → Measure Ω
  probability : ∀ᵐ w ∂ν, IsProbabilityMeasure (law w)
  total : ∀ A : Set Ω, MeasurableSet A → ν.real A = ∫ w, (law w).real A ∂ν
  samples : ∀ᵐ w ∂ν, Samples (law w) Z b σ

theorem conditional (Z : ℕ → Ω → X) (hZ : ∀ j, Measurable (Z j))
    (hσ : 0 < σ) (hs : 0 < s) (h : History ν Z b σ) :
    ν.real {ω | b*s ≤ ‖partialSum Z b ω‖} ≤ 2*Real.exp (-(b:ℝ)*s^2/(4*σ^2)) := by
  let A := {ω | b*s ≤ ‖partialSum Z b ω‖}
  let c := 2*Real.exp (-(b:ℝ)*s^2/(4*σ^2))
  have hm : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_partialSum hZ b).norm
  rw [h.total _ hm]
  have hc : (∫ _ : Ω, c ∂ν) = c := by simp
  refine le_trans ?_ hc.le
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
    (integrable_const c)
  filter_upwards [h.probability,h.samples] with w hw ht
  letI := hw
  exact concentration Z hZ hσ hs ht

/-- At the prescribed batch size, all batch means satisfy the error
threshold simultaneously except on an event of probability at most ρ. -/
theorem simultaneous (Z : Fin T → ℕ → Ω → X) (hZ : ∀ i j, Measurable (Z i j))
    (hT : 0 < T) (hρ : 0 < ρ) (hd : 0 < D) (hσ : 0 < σ) (hδ : 0 < δ)
    (hb : 64 * σ^2 * D^2 / δ^2 * Real.log (2*T/ρ) ≤ b)
    (h : ∀ i, History ν (Z i) b σ) :
    ν.real (⋃ i, {ω | b*(δ/(4*D)) ≤ ‖partialSum (Z i) b ω‖}) ≤ ρ := by
  have hi (i : Fin T) : ν.real {ω | b*(δ/(4*D)) ≤ ‖partialSum (Z i) b ω‖} ≤ ρ/T :=
    (conditional (Z i) (hZ i) hσ (by positivity : 0 < δ/(4*D)) (h i)).trans
      (Inexact.batch_size hT hρ hd hσ hδ hb)
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity)]

end Feasibility.Batch
