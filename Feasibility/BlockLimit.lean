import Feasibility.SurvivorBoxes
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Removing the dissection tolerance

Enlarge the target by the same radius as the perturbations of the two
sets. Convex combinations do not amplify that radius. Compactness then
gives convergence of the enlarged volumes to the original volume.
-/

noncomputable section
namespace Feasibility.Survivors.Dissection
open MeasureTheory Metric Filter
open scoped Topology

theorem passage {d : ℕ} (h : ∀ ε : ℝ, 0 < ε → ∀ k, Claim d ε k) :
    MultiplicativeBM d := by
  intro P Q C hp _ hq _ hc _ hpv hqv a b ha hb hab hmix
  obtain ⟨A, rfl⟩ := cover hp hpv
  obtain ⟨B, rfl⟩ := cover hq hqv
  have hlim : Tendsto (fun ε => volume.real (cthickening ε C)) (𝓝[>] (0 : ℝ))
      (𝓝 (volume.real C)) :=
    ((ENNReal.tendsto_toReal hc.measure_lt_top.ne).comp
      (tendsto_measure_cthickening_of_isCompact (μ := volume) hc)).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨k, hk⟩ := exists_nat_gt ((width A + width B) / (ε / 2))
  have hw := ((div_lt_iff₀ (half_pos hε)).mp hk).le
  refine h ε hε k a b ha hb hab A B _ hw hc.cthickening ?_ hpv hqv
  rintro x _ y _ ⟨u, hu, hxu⟩ ⟨v, hv, hyv⟩
  apply mem_cthickening_of_dist_le _ _ _ _ (hmix u hu v hv)
  rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
  calc
    _ ≤ ‖a • (x-u)‖ + ‖b • (y-v)‖ := norm_add_le _ _
    _ ≤ a * ε + b * ε := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hxu ha) (mul_le_mul_of_nonneg_left hyv hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

end Feasibility.Survivors.Dissection
