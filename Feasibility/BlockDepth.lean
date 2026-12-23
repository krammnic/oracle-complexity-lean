import Feasibility.SurvivorRun
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Depth of the actual centroid from multiplicative Brunn–Minkowski

The log survival function admits an affine upper bound at the mean.
Integrating its exponential by a staircase of mesh 1/32 suffices for
the one-third constant. This uses no differentiability or absolute
continuity of the distribution of the scalar projection.
-/

noncomputable section
namespace Feasibility.Survivors
open MeasureTheory Set Real Filter

namespace Centroid

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- If a central tail omits positive mass, some tail strictly to the
right of the mean has positive mass as well. -/
theorem right_tail {f : X → ℝ} {b : ℝ} (hf : Integrable f μ)
    (hmean : (∫ x, f x ∂μ) = μ.real univ * b)
    (hsmall : μ.real {x | b ≤ f x} < μ.real univ) :
    ∃ y > b, 0 < μ.real {x | y ≤ f x} := by
  by_contra! h
  have hq (q : ℚ) : ∀ᵐ x ∂μ, b < (q : ℝ) → f x < q := by
    by_cases hq : b < (q : ℝ)
    · have hz : μ {x | (q : ℝ) ≤ f x} = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top μ _)).mp ((h _ hq).antisymm measureReal_nonneg)
      rw [ae_iff]
      simpa only [hq, true_implies, not_lt] using hz
    · exact Eventually.of_forall fun _ hb => (hq hb).elim
  have hle : ∀ᵐ x ∂μ, f x ≤ b := by
    filter_upwards [ae_all_iff.mpr hq] with x hx
    apply le_of_not_gt
    intro hlt
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    exact (hx q hq₁).asymm hq₂
  have hi : Integrable (fun x => b - f x) μ := (integrable_const b).sub hf
  have hn : 0 ≤ᵐ[μ] fun x => b - f x :=
    hle.mono fun _ hx => sub_nonneg.mpr hx
  have hz : (fun x => b - f x) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    rw [integral_sub (integrable_const b) hf, integral_const, smul_eq_mul, hmean, sub_self]
  have he : {x | b ≤ f x} =ᵐ[μ] univ := by
    filter_upwards [hz] with x hx
    change b - f x = 0 at hx
    exact propext ⟨fun _ => mem_univ x, fun _ => (sub_eq_zero.mp hx).le⟩
  exact hsmall.ne (congrArg ENNReal.toReal (measure_congr he))

/-- Log concavity on the positive support, written at arbitrary
convex combinations rather than requiring an explicit domain. -/
def LogMix (F : ℝ → ℝ) :=
  ∀ x y a c : ℝ, 0 < F x → 0 < F y → 0 ≤ a → 0 ≤ c → a + c = 1 →
    a * log (F x) + c * log (F y) ≤ log (F (a*x + c*y))

theorem slopes {F : ℝ → ℝ} {x b y : ℝ} (hm : LogMix F)
    (hxb : x < b) (hby : b < y) (hx : 0 < F x) (hy : 0 < F y) :
    (log (F x) - log (F b)) / (b-x) ≤ (log (F b) - log (F y)) / (y-b) := by
  have h₁ := sub_pos.mpr hxb
  have h₂ := sub_pos.mpr hby
  have h₃ := sub_pos.mpr (hxb.trans hby)
  have h := hm x y ((y-b)/(y-x)) ((b-x)/(y-x)) hx hy
    (div_pos h₂ h₃).le (div_pos h₁ h₃).le (by field_simp)
  rw [show (y-b)/(y-x)*x + (b-x)/(y-x)*y = b by field_simp; ring] at h
  rw [div_le_div_iff₀ h₁ h₂]
  field_simp at h
  linarith only [(div_le_iff₀ h₃).mp h]

/-- An affine upper support for log F assembled from secant slopes. -/
theorem support {F : ℝ → ℝ} {b : ℝ} (hm : LogMix F) (ha : Antitone F)
    (hl : ∃ x < b, F b < F x) (hr : ∃ y > b, 0 < F y) :
    ∃ k > 0, ∀ s, F s ≤ F b * exp (k * (b-s)) := by
  obtain ⟨x, hx, hfx⟩ := hl
  obtain ⟨y, hy, hfy⟩ := hr
  have hb := hfy.trans_le (ha hy.le)
  let L : Set ℝ := {z | ∃ u < b, z = (log (F u) - log (F b)) / (b-u)}
  have hmemb : (log (F x) - log (F b)) / (b-x) ∈ L := ⟨x, hx, rfl⟩
  have hbound (v : ℝ) (hv : b < v) (hfv : 0 < F v) :
      ∀ z ∈ L, z ≤ (log (F b) - log (F v)) / (v-b) := by
    rintro _ ⟨u, hu, rfl⟩
    exact slopes hm hu hv (hb.trans_le (ha hu.le)) hfv
  have hsup : BddAbove L := ⟨_, hbound y hy hfy⟩
  refine ⟨sSup L, lt_of_lt_of_le ?_ (le_csSup hsup hmemb), fun s => ?_⟩
  · exact div_pos (sub_pos.mpr (log_lt_log hb hfx)) (sub_pos.mpr hx)
  by_cases hs : 0 < F s
  · rw [← exp_log hb, ← exp_add, ← log_le_iff_le_exp hs]
    rcases lt_trichotomy s b with h | h | h
    · have hu := le_csSup hsup (show (log (F s) - log (F b)) / (b-s) ∈ L from
        ⟨s, h, rfl⟩)
      linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hu]
    · simp [h]
    · have hu := csSup_le ⟨_, hmemb⟩ (hbound s h hs)
      linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hu]
  · exact (not_lt.mp hs).trans (mul_pos hb (exp_pos _)).le

/-- Integrate a bounded truncation of a variable using its tail.
One staircase step costs at most h times the mass at the old threshold. -/
theorem staircase {Y : X → ℝ} {p h : ℝ} (hi : Integrable Y μ)
    (hm : Measurable Y) (hp : 0 ≤ p) (hh : 0 < h)
    (ht : ∀ t, μ.real {x | t ≤ Y x} ≤ p * exp (1 - t)) (n : ℕ) :
    (∫ x, min (Y x) (n * h) ∂μ) ≤ p * (exp (1+h) - exp (1+h-n*h)) := by
  have hmin (t : ℝ) : Integrable (fun x => min (Y x) t) μ :=
    hi.inf (integrable_const t)
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, sub_self, mul_zero]
    exact integral_nonpos fun x => min_le_right _ _
  | succ n ih =>
    let A := {x | n * h ≤ Y x}
    have hA : MeasurableSet A := measurableSet_le measurable_const hm
    have hI := (integrable_const (μ := μ) h).indicator hA
    have hstep (x) : min (Y x) (((n+1 : ℕ) : ℝ) * h) ≤
        min (Y x) (n * h) + A.indicator (fun _ => h) x := by
      by_cases hx : n * h ≤ Y x
      · rw [indicator_of_mem (show x ∈ A from hx), min_eq_right hx, Nat.cast_succ,
          add_mul, one_mul]
        exact min_le_right _ _
      · rw [indicator_of_not_mem (show x ∉ A from hx), min_eq_left (not_le.mp hx).le,
          add_zero]
        exact min_le_left _ _
    refine (integral_mono (hmin _) ((hmin _).add hI) hstep).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hmin _) hI, integral_indicator_const _ hA, smul_eq_mul]
    have htail := mul_le_mul_of_nonneg_right (ht (n * h)) hh.le
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp h)
      (mul_nonneg hp (exp_pos (1 - n*h)).le)
    rw [Nat.cast_succ, show 1+h-(n+1:ℝ)*h = 1 - n*h by ring]
    rw [show 1+h-n*h = (1 - n*h) + h by ring, exp_add (1 - n*h) h] at ih
    unfold A
    linarith only [he, htail, ih]

private theorem mesh_exp : exp (1 + 1/32) < 3 := by
  have h := exp_bound_div_one_sub_of_interval (x := 1/32) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) + 1/32 = (33 : ℕ) * (1/32 : ℝ) by norm_num, exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le h 33).trans_lt (by norm_num)

/-- A bounded real random variable with log-concave survival places
at least a third of the total mass weakly above its mean. -/
theorem third {f : X → ℝ} {b : ℝ} (hi : Integrable f μ) (hm : Measurable f)
    (hmean : (∫ x, f x ∂μ) = μ.real univ * b)
    (hlow : ∃ a, ∀ᵐ x ∂μ, a ≤ f x) (hhigh : ∃ a, ∀ᵐ x ∂μ, f x ≤ a)
    (hlog : LogMix (fun s => μ.real {x | s ≤ f x})) :
    μ.real univ / 3 ≤ μ.real {x | b ≤ f x} := by
  apply le_of_not_gt
  intro hsmall
  have hsmall' : μ.real {x | b ≤ f x} < μ.real univ :=
    hsmall.trans_le (by linarith [measureReal_nonneg (μ := μ) (s := univ)])
  let F (s : ℝ) := μ.real {x | s ≤ f x}
  have ha : Antitone F := fun _ _ h => measureReal_mono (fun _ hx => h.trans hx)
  obtain ⟨a, ha'⟩ := hlow
  have hl : ∃ s < b, F b < F s := by
    refine ⟨min a b - 1, by linarith [min_le_right a b], ?_⟩
    have he : {x | min a b - 1 ≤ f x} =ᵐ[μ] univ := by
      filter_upwards [ha'] with x hx
      exact propext ⟨fun _ => mem_univ x, fun _ =>
        show min a b - 1 ≤ f x by linarith [min_le_left a b]⟩
    have he' : F (min a b - 1) = μ.real univ := congrArg ENNReal.toReal (measure_congr he)
    exact hsmall'.trans_eq he'.symm
  obtain ⟨k, hk, htail⟩ := support hlog ha hl (right_tail hi hmean hsmall')
  let Y (x : X) := 1 + k * (f x - b)
  have hY : Integrable Y μ :=
    (integrable_const _).add ((hi.sub (integrable_const _)).const_mul _)
  have hYm : Measurable Y := measurable_const.add (measurable_const.mul (hm.sub measurable_const))
  have hYmean : (∫ x, Y x ∂μ) = μ.real univ := by
    unfold Y
    have hmul : Integrable (fun x => k * (f x - b)) μ := (hi.sub (integrable_const b)).const_mul k
    rw [integral_add (integrable_const _) hmul,
      integral_const_mul, integral_sub hi (integrable_const b), hmean,
      integral_const, integral_const, smul_eq_mul, smul_eq_mul]
    ring
  have ht (t : ℝ) : μ.real {x | t ≤ Y x} ≤ F b * exp (1 - t) := by
    have hs : {x | t ≤ Y x} ⊆ {x | b + (t-1)/k ≤ f x} := by
      intro x hx
      change t ≤ 1 + k * (f x - b) at hx
      change b + (t-1)/k ≤ f x
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀' hk]
      linarith
    have he : k * (b - (b + (t-1)/k)) = 1 - t := by field_simp
    have hh := htail (b + (t-1)/k)
    rw [he] at hh
    exact (measureReal_mono hs).trans hh
  obtain ⟨u, hu⟩ := hhigh
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + k * (u-b)) * 32)
  have hcap : Y =ᵐ[μ] fun x => min (Y x) (N * (1/32)) := by
    filter_upwards [hu] with x hx
    apply (min_eq_left _).symm
    unfold Y
    linarith only [hN, mul_le_mul_of_nonneg_left hx hk.le]
  have hp : 0 ≤ F b := measureReal_nonneg
  have H := staircase hY hYm hp (by norm_num : (0:ℝ) < 1/32) ht N
  rw [← integral_congr_ae hcap, hYmean] at H
  have hlower : μ.real univ ≤ F b * 3 := H.trans
    (mul_le_mul_of_nonneg_left ((sub_le_self _ (exp_pos _).le).trans mesh_exp.le) hp)
  change F b < μ.real univ / 3 at hsmall
  linarith only [hlower, hsmall]

end Centroid
/-- Multiplicative Brunn–Minkowski restricted to compact convex sets.
C may be any compact convex set containing the weighted Minkowski sum. -/
def MultiplicativeBM (d : ℕ) : Prop :=
  ∀ A B C : Set (Space d), IsCompact A → Convex ℝ A → IsCompact B → Convex ℝ B →
    IsCompact C → Convex ℝ C → 0 < volume.real A → 0 < volume.real B →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) →
    volume.real A ^ a * volume.real B ^ b ≤ volume.real C

variable {d : ℕ} {P : Set (Space d)}

theorem log_survival (hbm : MultiplicativeBM d) (hk : IsCompact P)
    (hv : Convex ℝ P) (f : Space d →ₗ[ℝ] ℝ) :
    Centroid.LogMix (fun s => volume.real (side P f s)) := by
  intro x y a b hx hy ha hb hab
  have h := hbm _ _ _ (compact_side hk f x) (convex_side hv f x)
    (compact_side hk f y) (convex_side hv f y) (compact_side hk f (a*x+b*y))
    (convex_side hv f (a*x+b*y)) hx hy a b ha hb hab (by
      rintro u ⟨hu, hfu⟩ w ⟨hw, hfw⟩
      refine ⟨hv hu hw ha hb hab, ?_⟩
      change a * x + b * y ≤ f (a • u + b • w)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hfu ha) (mul_le_mul_of_nonneg_left hfw hb))
  have he := log_le_log (mul_pos (rpow_pos_of_pos hx a) (rpow_pos_of_pos hy b)) h
  rwa [log_mul (rpow_pos_of_pos hx a).ne' (rpow_pos_of_pos hy b).ne',
    log_rpow hx, log_rpow hy] at he

/-- Lebesgue centroid of the parameter body. -/
def centroid (P : Set (Space d)) : Space d :=
  (volume.real P)⁻¹ • ∫ x in P, x ∂volume

/-- Every linear functional sends the centroid to its scalar mean. -/
theorem centroid_mean (hk : IsCompact P) (hp : 0 < volume.real P)
    (f : Space d →ₗ[ℝ] ℝ) :
    (∫ x in P, f x ∂volume) = volume.real P * f (centroid P) := by
  have hi : Integrable (fun x => x) (volume.restrict P) :=
    continuous_id.continuousOn.integrableOn_compact hk
  have hf : (∫ x in P, f x ∂volume) = f (∫ x in P, x ∂volume) :=
    (LinearMap.toContinuousLinearMap f).integral_comp_comm hi
  rw [hf, centroid, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

/-- The actual centroid satisfies the weak central halfspace bound
used by the fixed-map adversary, assuming only multiplicative BM. -/
theorem depth_centroid (hbm : MultiplicativeBM d) : Depth (centroid (d := d)) := by
  intro P _ hk hv hp v
  let f := linear v
  let μ := volume.restrict P
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have hμ : μ.real univ = volume.real P := measureReal_restrict_apply_univ _
  have hs (t) : μ.real {x | t ≤ f x} = volume.real (side P f t) := by
    rw [show μ = volume.restrict P from rfl, measureReal_restrict_apply' hk.measurableSet,
      inter_comm, side]
  have hc := f.continuous_of_finiteDimensional
  have hi : Integrable f μ := hc.continuousOn.integrableOn_compact hk
  have hm : (∫ x, f x ∂μ) = μ.real univ * f (centroid P) := by
    rw [hμ]
    exact centroid_mean hk hp f
  have hne := nonempty_of_measureReal_ne_zero hp.ne'
  obtain ⟨u, _, hu⟩ := hk.exists_isMinOn hne hc.continuousOn
  obtain ⟨w, _, hw⟩ := hk.exists_isMaxOn hne hc.continuousOn
  have hmem : ∀ᵐ x ∂μ, x ∈ P := ae_restrict_mem hk.measurableSet
  have hlog : Centroid.LogMix (fun t => μ.real {x | t ≤ f x}) := by
    simp_rw [hs]
    exact log_survival hbm hk hv f
  have h := Centroid.third hi hc.measurable hm
    ⟨f u, hmem.mono (fun _ hx => hu hx)⟩ ⟨f w, hmem.mono (fun _ hx => hw hx)⟩ hlog
  rw [hμ, hs] at h
  exact h

end Feasibility.Survivors
