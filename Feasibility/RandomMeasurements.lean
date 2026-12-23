import Feasibility.RandomLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
From a span of gradients to a list of measurements. The list and the recorded
directions in the tail bound may both depend on the random sample.
-/
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace Feasibility.RandomRank
variable {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype I]

def project (v : I → X) (x : X) := ∑ i, ⟪v i, x⟫ • v i

omit [Fintype I] in
theorem same_readings {v : I → X} {u x y : X}
    (hu : u ∈ Submodule.span ℝ (Set.range v))
    (h : ∀ i, ⟪v i, x⟫ = ⟪v i, y⟫) : ⟪u,x-y⟫ = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    rw [inner_sub_right, h i, sub_self]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
  | smul _ _ _ hh => rw [real_inner_smul_left, hh, mul_zero]

/-- Queries of any differentiable scalar whose gradients are in the measured
span can be answered from the readings alone. -/
theorem simulate {v : I → X} (hv : Orthonormal ℝ v)
    {f : X → ℝ} {g : X → X}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, g z ∈ Submodule.span ℝ (Set.range v)) (x : X) :
    f x = f (project v x) := by
  let y := project v x
  let path (t : ℝ) := y + t • (x-y)
  have he (i : I) : ⟪v i, x⟫ = ⟪v i, y⟫ :=
    (hv.inner_right_fintype (fun j => ⟪v j, x⟫) i).symm
  have hd (t : ℝ) : HasDerivAt (f ∘ path) 0 t := by
    have ht : HasDerivAt path (x-y) t := by
      simpa [path] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
    have hh := (hf (path t)).comp_hasDerivAt t ht
    have hzero : (innerSL ℝ (g (path t))) (x-y) = 0 := same_readings (hg _) he
    rwa [hzero] at hh
  have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simpa [path, y] using hh

/-- A unit direction in the measured span cannot have a projection exceeding
the Euclidean norm of the readings. -/
theorem energy {v : I → X} (hv : Orthonormal ℝ v) (x : X) {u : X}
    (hu : u ∈ Submodule.span ℝ (Set.range v)) (hn : ‖u‖ = 1) :
    ⟪u,x⟫^2 ≤ ∑ i, ⟪v i,x⟫^2 := by
  have he (i : I) : ⟪v i, x⟫ = ⟪v i, project v x⟫ :=
    (hv.inner_right_fintype (fun j => ⟪v j, x⟫) i).symm
  have ht := same_readings hu he
  rw [inner_sub_right, sub_eq_zero] at ht
  have ha := abs_real_inner_le_norm u (project v x)
  rw [hn, one_mul] at ha
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs, ← real_inner_self_eq_norm_sq] at hsq
  rw [ht]
  apply hsq.trans_eq
  simpa only [sq, starRingEnd_apply, star_trivial, project] using
    hv.inner_sum (fun i => ⟪v i, x⟫) (fun i => ⟪v i, x⟫) Finset.univ

/-- Tail bound after the exponential moment of the readings is established.
No union bound on the number of recorded directions is needed. -/
theorem tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → I → X} {x : Ω → X} {S : Set Ω} {d τ K : ℝ}
    (hs : MeasurableSet S) (hd : 0 ≤ d) (ht : 0 ≤ τ)
    (h : ∀ ω ∈ S, Orthonormal ℝ (v ω) ∧ ∃ u ∈ Submodule.span ℝ (Set.range (v ω)),
      ‖u‖ = 1 ∧ τ/2 < ⟪u, x ω⟫)
    (hi : Integrable (fun ω => exp (d/4 * ∑ i, ⟪v ω i,x ω⟫^2)) μ)
    (hm : (∫ ω, exp (d/4 * ∑ i, ⟪v ω i,x ω⟫^2) ∂μ) ≤ K) :
    μ.real S ≤ K * exp (-d*τ^2/16) := by
  let c := exp (d*τ^2/16)
  have hle (ω : Ω) : S.indicator (fun _ => c) ω ≤ exp (d/4 * ∑ i, ⟪v ω i,x ω⟫^2) := by
    by_cases hw : ω ∈ S
    · obtain ⟨hv,u,hu,hn,ha⟩ := h ω hw
      rw [Set.indicator_of_mem hw]
      apply exp_le_exp.mpr
      have hh := (pow_le_pow_left₀ (by positivity) ha.le 2).trans (energy hv (x ω) hu hn)
      linarith [mul_le_mul_of_nonneg_left hh hd]
    · rw [Set.indicator_of_not_mem hw]
      exact (exp_pos _).le
  have hh := (integral_mono ((integrable_const c).indicator hs) hi hle).trans hm
  rw [integral_indicator_const c hs, smul_eq_mul] at hh
  refine le_of_mul_le_mul_right (hh.trans_eq ?_) (show 0 < c from exp_pos _)
  unfold c
  rw [mul_assoc, ← exp_add, show -d*τ^2/16 + d*τ^2/16 = 0 by ring, exp_zero, mul_one]

end Feasibility.RandomRank
