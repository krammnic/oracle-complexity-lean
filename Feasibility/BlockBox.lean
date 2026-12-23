import Feasibility.BlockDepth
import Mathlib.Analysis.MeanInequalities

/-!
# The box case of multiplicative Brunn–Minkowski

For each coordinate, use the same interpolation parameter in both
intervals. A zero-length target interval is handled without dividing.
Weighted AM–GM on the side lengths then gives the product inequality.
-/

noncomputable section
namespace Feasibility.Survivors
open MeasureTheory Set Real

private theorem interval_parameter {l u z : ℝ} (hl : l ≤ z) (hu : z ≤ u) :
    ∃ t ∈ Icc (0:ℝ) 1, l + t*(u-l) = z := by
  rcases (hl.trans hu).eq_or_lt with h|h
  · exact ⟨0, ⟨le_rfl,zero_le_one⟩, by linarith⟩
  have hd := sub_pos.mpr h
  refine ⟨(z-l)/(u-l), ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right hu _)⟩, ?_⟩
  rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]

private theorem interval_point {l u t : ℝ} (h : l ≤ u) (ht : t ∈ Icc (0:ℝ) 1) :
    l+t*(u-l) ∈ Icc l u := by
  have hp := sub_nonneg.mpr h
  exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 hp),
    by linarith only [mul_le_of_le_one_left hp ht.2]⟩

theorem box_mix_subset {d : ℕ} {a b : ℝ} {l u v w : Space d}
    (hlu : l ≤ u) (hvw : v ≤ w) {C : Set (Space d)}
    (h : ∀ x ∈ Icc l u, ∀ y ∈ Icc v w, a • x + b • y ∈ C) :
    Icc (a • l + b • v) (a • u + b • w) ⊆ C := by
  intro z hz
  have hp (i : Fin d) : ∃ t ∈ Icc (0:ℝ) 1,
      (a*l i+b*v i) + t*((a*u i+b*w i) - (a*l i+b*v i)) = z i :=
    interval_parameter (hz.1 i) (hz.2 i)
  choose t ht he using hp
  let x := fun i => l i + t i * (u i-l i)
  let y := fun i => v i + t i * (w i-v i)
  have hx : x ∈ Icc l u :=
    ⟨fun i => (interval_point (hlu i) (ht i)).1, fun i => (interval_point (hlu i) (ht i)).2⟩
  have hy : y ∈ Icc v w :=
    ⟨fun i => (interval_point (hvw i) (ht i)).1, fun i => (interval_point (hvw i) (ht i)).2⟩
  have hz' : a • x + b • y = z := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y]
    rw [← he i]
    ring
  rw [← hz']
  exact h x hx y hy

theorem mix_box {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    {l u v w : Space d} (hlu : l ≤ u) (hvw : v ≤ w) {C : Set (Space d)}
    (hk : IsCompact C) (h : ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc v w, a • x + b • y ∈ C) :
    volume.real (Set.Icc l u) ^ a * volume.real (Set.Icc v w) ^ b ≤ volume.real C := by
  have hle : a • l + b • v ≤ a • u + b • w := fun i =>
    add_le_add (mul_le_mul_of_nonneg_left (hlu i) ha) (mul_le_mul_of_nonneg_left (hvw i) hb)
  refine le_trans ?_ (measureReal_mono (box_mix_subset hlu hvw h) hk.measure_lt_top.ne)
  unfold Measure.real
  rw [volume_Icc_pi_toReal hlu, volume_Icc_pi_toReal hvw, volume_Icc_pi_toReal hle,
    ← finset_prod_rpow _ _ (fun i _ => sub_nonneg.mpr (hlu i)),
    ← finset_prod_rpow _ _ (fun i _ => sub_nonneg.mpr (hvw i)), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => mul_nonneg
    (rpow_nonneg (sub_nonneg.mpr (hlu i)) _) (rpow_nonneg (sub_nonneg.mpr (hvw i)) _)) ?_
  intro i _
  refine (geom_mean_le_arith_mean2_weighted ha hb (sub_nonneg.mpr (hlu i))
    (sub_nonneg.mpr (hvw i)) hab).trans_eq ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Feasibility.Survivors
