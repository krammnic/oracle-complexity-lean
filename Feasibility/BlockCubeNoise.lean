import Feasibility.BlockCubeDensity

/-!
# Trial replies with an absolutely continuous perturbation

Use an independent cube of radius τ/(100d²) inside the perturbation
ball. The resulting pair (a,b) has an absolutely continuous law, so
every Lebesgue-null set of exceptional graph inputs has zero trial mass.
-/
noncomputable section
namespace Feasibility.BlockWitness.Cube
open MeasureTheory Set Real
open scoped ENNReal

variable {d r : ℕ}

abbrev NoisyDraw (d : ℕ) := TrialDraw d × TrialDraw d

def noise (d : ℕ) (ℓ : ℝ) := exp (-3*ℓ/4) / (100 * (d:ℝ)^2)

def noiseLaw {d : ℕ} (_hd : 0 < d) (ℓ : ℝ) : Measure (TrialDraw d) := law _ (noise d ℓ)

instance noise_probability (hd : 0 < d) (ℓ : ℝ) : IsProbabilityMeasure (noiseLaw hd ℓ) :=
  probability _ (by unfold noise; positivity)

abbrev noisy (hd : 0 < d) (ℓ : ℝ) := (trial d).prod (noiseLaw hd ℓ)

def noisyVector (ω : NoisyDraw d) := vector ω.1

def draw (s : ℝ) (ω : TrialDraw d) : Vec d := (WithLp.equiv 2 _).symm (clip s ω)

def perturb (ℓ : ℝ) (ω : NoisyDraw d) := draw (noise d ℓ) ω.2

def pair (T : Mat d) (ℓ : ℝ) (ω : NoisyDraw d) :=
  (perturb ℓ ω - T (noisyVector ω),noisyVector ω)

theorem noisy_continuous {d : ℕ} : Continuous (noisyVector (d := d)) :=
  continuous_vector.comp continuous_fst

theorem noisy_radius (ω : NoisyDraw d) : ‖noisyVector ω‖ ≤ √(d:ℝ) := radius ω.1

theorem noisy_unit (hd : 0 < d) (u : MatrixDraw d) (ω : Fin r → NoisyDraw d) :
    ∀ i, |point (matrix u) (samples noisyVector r ω) i| ≤ 1 :=
  unit hd u (fun i => (ω i).1)

theorem marginal (hd : 0 < d) (ℓ : ℝ) (P : Set (TrialDraw d)) :
    (noisy hd ℓ).real (Prod.fst ⁻¹' P) = (trial d).real P := by
  have e : (Prod.fst ⁻¹' P : Set (NoisyDraw d)) = P ×ˢ univ := by ext; simp
  rw [e,noisy,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]

theorem noisy_rotated (hd : 0 < d) (ℓ : ℝ) : RotatedDensity (noisy hd ℓ) noisyVector 1 := by
  intro a c h F z t ht
  exact (marginal hd ℓ {ω | ∀ i, |F (vector ω) i - z i| ≤ t i}).trans_le
    (rotated d a c h F z t ht)

theorem noisy_joint (hd : 0 < d) (ℓ : ℝ) (r : ℕ) :
    BoxDensity ((matrixLaw hd).prod (iid (noisy hd ℓ) r))
      (fun x => point (matrix x.1) (samples noisyVector r x.2)) ((2*(d:ℝ)^2)^(d^2)) := by
  apply joint_with hd r (b := noisyVector)
  intro z t ht
  exact (marginal hd ℓ {ω | ∀ i, |vector ω i - z i| ≤ t i}).trans_le
    (trial_density d z t ht)

theorem noise_norm (hd : 0 < d) (ℓ : ℝ) (ω : NoisyDraw d) :
    ‖perturb ℓ ω‖ ≤ exp (-3*ℓ/4)/(100*d) := by
  have hn : 0 ≤ noise d ℓ := by unfold noise; positivity
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h : ‖perturb ℓ ω‖^2 ≤ (d:ℝ)*(noise d ℓ)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin d, (noise d ℓ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        exact cap_le hn _
      _ = _ := by simp
  have h' : ‖perturb ℓ ω‖ ≤ (d:ℝ)*noise d ℓ := by
    have hs := mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ (d:ℝ)^2 by nlinarith)
      (sq_nonneg (noise d ℓ))
    exact le_of_sq_le_sq (by rw [mul_pow]; exact h.trans hs) (by positivity)
  refine h'.trans_eq ?_
  unfold noise
  field_simp
  ring

theorem pair_error (T : Mat d) (hd : 0 < d) (ℓ : ℝ) (ω : NoisyDraw d) :
    ‖(pair T ℓ ω).1 + T (noisyVector ω)‖ ≤ exp (-3*ℓ/4)/(100*d) := by
  simp only [pair,sub_add_cancel]
  exact noise_norm hd ℓ ω

theorem draw_continuous {d : ℕ} (s : ℝ) : Continuous (draw (d:=d) s) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp
    (continuous_clip _ _)

theorem draw_ac (d : ℕ) (s : ℝ) :
    Measure.map (draw s) (law (Fin d) s) ≪ (volume : Measure (Vec d)) := by
  let E := (WithLp.equiv 2 (Fin d → ℝ)).symm
  have hE : MeasurePreserving E volume volume := PiLp.volume_preserving_equiv_symm _
  have hae : draw s =ᵐ[law (Fin d) s] E := by
    have he : ∀ᵐ x ∂(volume.restrict (support (Fin d) s)), x ∈ support (Fin d) s :=
      ae_restrict_mem measurableSet_Icc
    have hsub : law (Fin d) s ≪ volume.restrict (support (Fin d) s) :=
      Measure.smul_absolutelyContinuous
    filter_upwards [hsub.ae_le he] with x hx
    exact congrArg E (clip_eq hx)
  have hsub : law (Fin d) s ≪ volume :=
    Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  rw [Measure.map_congr hae]
  exact (hsub.map hE.measurable).trans (hE.map_eq ▸ Measure.AbsolutelyContinuous.refl _)

/-- Translation of the second coordinate by a function of the first
one preserves product volume. -/
theorem shear (T : Mat d) :
    MeasurePreserving (fun x : Vec d × Vec d => (x.1,x.2 - T x.1))
      (volume.prod volume) (volume.prod volume) := by
  have h : Measurable (fun x : Vec d × Vec d => (x.1,x.2 - T x.1)) :=
    measurable_fst.prodMk (measurable_snd.sub
      (T.continuous_of_finiteDimensional.measurable.comp measurable_fst))
  refine ⟨h,Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply h hS, Measure.prod_apply (h hS), Measure.prod_apply hS]
  exact lintegral_congr fun x => (measurePreserving_sub_right volume (T x)).measure_preimage
    ((measurable_const.prodMk measurable_id hS).nullMeasurableSet)

theorem pair_null (hd : 0 < d) (ℓ : ℝ) (T : Mat d) :
    Measure.QuasiMeasurePreserving (pair T ℓ) (noisy hd ℓ) (volume.prod volume) := by
  have h : Measure.QuasiMeasurePreserving (Prod.map (draw 1) (draw (noise d ℓ)))
      (noisy hd ℓ) (volume.prod volume) := by
    have hm := (draw_continuous (d:=d) 1).measurable
    have hn := (draw_continuous (d:=d) (noise d ℓ)).measurable
    refine ⟨hm.prodMap hn, ?_⟩
    rw [noisy, ← Measure.map_prod_map _ _ hm hn]
    exact (draw_ac d 1).prod (draw_ac d (noise d ℓ))
  exact (Measure.measurePreserving_swap.comp (shear T)).quasiMeasurePreserving.comp h

end Feasibility.BlockWitness.Cube
