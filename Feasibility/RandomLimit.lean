import Feasibility.RandomRank
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Almost-everywhere bounds in the limiting-tests argument, and transfer from
limiting signs to finite experiments under a fixed finite measure.
-/

open Filter Topology MeasureTheory
namespace Feasibility.RandomRank
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform L¹ bound suffices at the dyadic scales, without pointwise bounds
on the derivatives or any uniform exceptional set supplied as an assumption. -/
theorem dyadic {F : ℕ → Ω → E} {C : ℝ} (hi : ∀ n, Integrable (F n) μ)
    (hu : ∀ n, (∫ x, ‖F n x‖ ∂μ) ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n => ((1/2 : ℝ)^n) • F n x) atTop (𝓝 0) := by
  let G (n : ℕ) (x : Ω) := ((1/2 : ℝ)^n) • F n x
  have hG (n : ℕ) : Integrable (G n) μ := (hi n).smul _
  have hn (n : ℕ) : 0 ≤ ∫ x, ‖G n x‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  have hs : Summable (fun n => ∫ x, ‖G n x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le hn ?_
      ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_right C)
    intro n
    simp only [G, norm_smul, Real.norm_of_nonneg (show 0 ≤ (1/2 : ℝ)^n by positivity),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hu n) (by positivity)
  have ha (n : ℕ) : AEMeasurable (fun x => ‖G n x‖ₑ) μ := (hG n).1.enorm
  have ht : (∫⁻ x, ∑' n, ‖G n x‖ₑ ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum ha]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hG _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum ha) ht] with x hx
  have hh : Summable (fun n => (‖G n x‖₊ : ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hx.ne
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hh.tendsto_atTop_zero

/-- The selected minors may use a subsequence depending on the matrix.
The derivative error still vanishes simultaneously at all selected pairs. -/
theorem dyadic_all {I : Type*} [Countable I] {F : ℕ → I → Ω → E}
    (hi : ∀ i n, Integrable (F n i) μ)
    (hu : ∀ i, ∃ C : ℝ, ∀ n, (∫ x, ‖F n i x‖ ∂μ) ≤ C) :
    ∀ᵐ x ∂μ, ∀ i (σ : ℕ → ℕ), StrictMono σ →
      Tendsto (fun n => ((1/2 : ℝ)^(σ n)) • F (σ n) i x) atTop (𝓝 0) := by
  rw [ae_all_iff]
  intro i
  obtain ⟨_,hi'⟩ := hu i
  filter_upwards [dyadic (F := fun n => F n i) (hi i) hi'] with x hx
  exact fun _ hσ => hx.comp hσ.tendsto_atTop

/-- Convergence to nonvanishing values implies simultaneous stabilization
of an arbitrary finite collection of strict polynomial tests. -/
theorem stabilize {I : Type*} [Finite I] {f : ℕ → I → Ω → ℝ} {g : I → Ω → ℝ}
    (ht : ∀ i, ∀ᵐ x ∂μ, Tendsto (fun n => f n i x) atTop (𝓝 (g i x)))
    (hn : ∀ i, ∀ᵐ x ∂μ, g i x ≠ 0) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ i, (f n i x < 0 ↔ g i x < 0) ∧ (0 < f n i x ↔ 0 < g i x) := by
  filter_upwards [ae_all_iff.mpr ht, ae_all_iff.mpr hn] with x hx hzero
  rw [eventually_all]
  intro i
  rcases lt_or_gt_of_ne (hzero i) with h|h
  · filter_upwards [(hx i).eventually (gt_mem_nhds h)] with n he
    exact ⟨iff_of_true he h, iff_of_false (not_lt.mpr he.le) (not_lt.mpr h.le)⟩
  · filter_upwards [(hx i).eventually (lt_mem_nhds h)] with n he
    exact ⟨iff_of_false (not_lt.mpr he.le) (not_lt.mpr h.le), iff_of_true he h⟩

/-- Event probabilities converge when the simulated queries eventually agree
almost surely. This applies to any test on the leaf label and the sample. -/
theorem transfer [IsFiniteMeasure μ] {s : ℕ → Set Ω} {t : Set Ω}
    (hs : ∀ n, MeasurableSet (s n)) (ht : MeasurableSet t)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ s n ↔ x ∈ t) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real t)) := by
  let F (n : ℕ) := (s n).indicator (1 : Ω → ℝ)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (measurable_one.indicator (hs n)).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ 1 := by
    filter_upwards with x
    by_cases h' : x ∈ s n <;> simp [F, h']
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop
      (𝓝 (t.indicator (1 : Ω → ℝ) x)) := by
    filter_upwards [h] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    by_cases h' : x ∈ t <;> simp [F, hn, h']
  have hv := tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall hm) ⟨1, Eventually.of_forall hb⟩ hlim
  simpa only [F, integral_indicator_one ht, integral_indicator_one (hs _)] using hv

end Feasibility.RandomRank
