import Feasibility.BlockDepth
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Coordinate quantiles of compact sets

The splitting plane has volume zero. This gives exact additivity of
the two closed pieces and continuity of the mass below the plane by
dominated convergence. Neither argument requires convexity.
-/

noncomputable section
namespace Feasibility.Survivors
open MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ} {P : Set (Space d)}

def low (P : Set (Space d)) (i : Fin d) (t : ℝ) := P ∩ {x | x i ≤ t}
def high (P : Set (Space d)) (i : Fin d) (t : ℝ) := P ∩ {x | t ≤ x i}

theorem compact_low (hk : IsCompact P) (i : Fin d) (t : ℝ) : IsCompact (low P i t) :=
  hk.inter_right (isClosed_le (continuous_apply i) continuous_const)

theorem compact_high (hk : IsCompact P) (i : Fin d) (t : ℝ) : IsCompact (high P i t) :=
  hk.inter_right (isClosed_le continuous_const (continuous_apply i))

theorem convex_low (hv : Convex ℝ P) (i : Fin d) (t : ℝ) : Convex ℝ (low P i t) :=
  hv.inter (convex_halfSpace_le (LinearMap.proj i : Space d →ₗ[ℝ] ℝ).isLinear t)

theorem convex_high (hv : Convex ℝ P) (i : Fin d) (t : ℝ) : Convex ℝ (high P i t) :=
  hv.inter (convex_halfSpace_ge (LinearMap.proj i : Space d →ₗ[ℝ] ℝ).isLinear t)

theorem low_union_high (P : Set (Space d)) (i : Fin d) (t : ℝ) :
    low P i t ∪ high P i t = P := by
  ext x
  simp only [low, high, mem_union, mem_inter_iff, mem_setOf_eq, ← and_or_left,
    le_total, and_true]

theorem coord_null (i : Fin d) (t : ℝ) :
    volume {x : Space d | x i = t} = 0 :=
  Measure.pi_hyperplane (fun _ => (volume : Measure ℝ)) i t

theorem split_volume (hk : IsCompact P) (i : Fin d) (t : ℝ) :
    volume.real (low P i t) + volume.real (high P i t) = volume.real P := by
  have hz : volume (low P i t ∩ high P i t) = 0 :=
    measure_mono_null (fun _ hx => le_antisymm hx.1.2 hx.2.2) (coord_null i t)
  rw [← measureReal_union_add_inter (compact_high hk i t).measurableSet
    (compact_low hk i t).measure_lt_top.ne (compact_high hk i t).measure_lt_top.ne,
    low_union_high, measureReal_def (s := low P i t ∩ high P i t), hz,
    ENNReal.toReal_zero, add_zero]

theorem continuous_low (hk : IsCompact P) (i : Fin d) :
    Continuous (fun t => volume.real (low P i t)) := by
  let μ := volume.restrict P
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  let A (t : ℝ) := {x : Space d | x i ≤ t}
  let F (t : ℝ) := (A t).indicator (fun _ => (1 : ℝ))
  have hA (t) : MeasurableSet (A t) :=
    (isClosed_le (continuous_apply i) continuous_const).measurableSet
  have he (t) : volume.real (low P i t) = ∫ x, F t x ∂μ := by
    unfold F μ
    rw [integral_indicator_const _ (hA t), smul_eq_mul, mul_one,
      measureReal_restrict_apply (hA t), inter_comm]
    rfl
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s =>
      Eventually.of_forall fun x => ?_) (integrable_const _) ?_
  · exact (measurable_const.indicator (hA s)).aestronglyMeasurable
  · by_cases hx : x ∈ A s <;> simp [F, hx]
  · have hne : ∀ᵐ x ∂μ, x i ≠ t :=
      ae_restrict_of_ae (Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i t)
    filter_upwards [hne] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [lt_mem_nhds h] with s hs
      simp [F, A, h.le, hs.le]
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [F, A, not_le.mpr h, not_le.mpr hs]

theorem quantile (hk : IsCompact P) (i : Fin d) {u v q : ℝ}
    (huv : u ≤ v) (hb : ∀ x ∈ P, u ≤ x i ∧ x i ≤ v) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ∃ t ∈ Set.Icc u v, volume.real (low P i t) = q * volume.real P := by
  have hzero : volume (low P i u) = 0 :=
    measure_mono_null (fun x hx => le_antisymm hx.2 (hb x hx.1).1) (coord_null i u)
  have htop : low P i v = P :=
    Subset.antisymm inter_subset_left (fun x hx => ⟨hx, (hb x hx).2⟩)
  apply intermediate_value_Icc huv (continuous_low hk i).continuousOn
  change volume.real (low P i u) ≤ q * volume.real P ∧
    q * volume.real P ≤ volume.real (low P i v)
  rw [htop, measureReal_def (s := low P i u), hzero, ENNReal.toReal_zero]
  exact ⟨mul_nonneg hq.1 measureReal_nonneg, mul_le_of_le_one_left measureReal_nonneg hq.2⟩

end Feasibility.Survivors
