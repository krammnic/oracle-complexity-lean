import Feasibility.SimulationClass

/-! # The arbitrary-success form of Lemma 3.1

The input index is pre-sampled uniformly and independently of the
external tape. No minimum success probability per input is needed here.
-/
noncomputable section
namespace Feasibility.Disclosure.Simulation
open Feasibility.Screening.Cubes MeasureTheory Tree
variable {Ω H X Y : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {m S n k : ℕ}

theorem mean_disclosure {O : Oracle m S X Y} (hm : 0 < m) (hs : Masks O)
    (P : Ω → Policy X Y H) (h : Ω → H)
    (A : World m S → Set Ω) (C : World m S → Ω → ℝ)
    (ha : ∀ θ, MeasurableSet (A θ)) (hc : ∀ θ, Integrable (C θ) ν)
    (hr : ∀ θ, ∀ᵐ ω ∂ν, Outcome O (P ω) θ (h ω)
      ((A θ).indicator (1 : Ω → ℝ) ω) (C θ ω)) :
    ((∑ θ, ν.real (A θ)) / (Fintype.card (World m S) : ℝ)) * m * S ≤
      30 * (1 + (∑ θ, ∫ ω, C θ ω ∂ν) / (Fintype.card (World m S) : ℝ)) := by
  let B : World m S → Ω → ℝ := fun θ => (A θ).indicator 1
  have hb : ∀ θ, Integrable (B θ) ν :=
    fun θ => (integrable_const (1 : ℝ)).indicator (ha θ)
  have he (θ) : (∫ ω, B θ ω ∂ν) = ν.real (A θ) := integral_indicator_one (ha θ)
  have point : ∀ᵐ ω ∂ν,
      inputMean B ω * (m:ℝ) * S ≤ 30 * (inputMean C ω + 1) := by
    filter_upwards [ae_all_iff.mpr hr] with ω hw
    obtain ⟨t,run,ok,cost⟩ :=
      simulate_root hm (screening_of_masks hm hs) (P ω) (h ω)
        (fun θ => B θ ω) (fun θ => C θ ω) hw
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ok (Nat.cast_nonneg m)) (Nat.cast_nonneg S)).trans
        (run_disclosure hm t (inputMean C ω) run cost)
  have cost := integrable_inputMean hc
  have hbnd := integral_mono_ae
    (((integrable_inputMean hb).mul_const (m : ℝ)).mul_const (S : ℝ))
    ((cost.add (integrable_const 1)).const_mul (30 : ℝ)) point
  simp only [Pi.add_apply] at hbnd
  rw [integral_mul_const, integral_mul_const, integral_const_mul, integral_add cost
    (integrable_const 1), integral_const,integral_inputMean hb,integral_inputMean hc] at hbnd
  have hnu : ν.real Set.univ = 1 := by simp [Measure.real]
  simp only [he,hnu,smul_eq_mul,one_mul] at hbnd
  linarith only [hbnd]

/-- Lemma 3.1 for the smooth objective in ordinary n-dimensional
coordinates. The geometric assumptions are the explicit parameters of
the nested-cube construction and the chosen coordinate splitting. -/
theorem Parameters.average_disclosure (p : Parameters m S)
    (e : V n ≃ₗᵢ[ℝ] Data.Full m k)
    (P : Ω → Policy (V n) (ℝ × V n) H) (h : Ω → H)
    (A : World m S → Set Ω) (C : World m S → Ω → ℝ)
    (ha : ∀ θ, MeasurableSet (A θ)) (hc : ∀ θ, Integrable (C θ) ν)
    (hr : ∀ θ, ∀ᵐ ω ∂ν, Outcome (p.ambient e) (P ω) θ (h ω)
      ((A θ).indicator (1 : Ω → ℝ) ω) (C θ ω)) :
    ((∑ θ, ν.real (A θ)) / (Fintype.card (World m S) : ℝ)) * m * S ≤
      30 * (1 + (∑ θ, ∫ ω, C θ ω ∂ν) / (Fintype.card (World m S) : ℝ)) :=
  mean_disclosure p.hm (p.ambient_masks e) P h A C ha hc hr

end Feasibility.Disclosure.Simulation
