import Feasibility.SimulationClass

/-!
# Uniform smooth lower bound, including adaptive algorithms

For μ=0 this proves the smooth query lower profile on all scales. For
positive μ this construction proves the strongly convex profile when
√(L/μ) ≥ 2048. The bounded-condition case uses another family.
-/
noncomputable section
namespace Feasibility.Disclosure.Simulation

open Feasibility.Screening.Cubes Feasibility.Profile MeasureTheory
variable {n m : ℕ} {Ω H : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {P : Ω → Policy (V n) (ℝ × V n) H} {h : Ω → H}
  {Q μ L D δ q : ℝ}

/-- The policy and its initial state depend on the tape, but are fixed
before choosing an input. Only the exact value and gradient are returned.
The indices m and S belong to the presentation of the input family and
never enter the policy state or its step function as extra information. -/
def SolvesSmooth {n : ℕ} (ν : Measure Ω)
    (P : Ω → Policy (V n) (ℝ × V n) H) (h : Ω → H) (Q μ L D δ : ℝ) : Prop :=
  ∀ {m S : ℕ} (O : Oracle m S (V n) (ℝ × V n)) (θ : World m S),
    Smooth O θ μ L D δ → PerInput ν P h Q O θ

/-- Cancel the geometric decay of the radii, including the factor m
from the starting radius and the factor m from smoothing. -/
theorem level_identity (hm : 0 < m) (D μ L : ℝ) (s : ℕ) :
    let r := D / Real.sqrt m / 64^s
    ((L-μ)/(4096*m)*r)*r/8 * (4096:ℝ)^s = (L-μ)*D^2/(32768*(m:ℝ)^2) := by
  intro r
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp := Real.sqrt_pos.mpr hm'
  have he : (4096:ℝ)^s = (64^s:ℝ)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [he]
  unfold r
  field_simp
  linear_combination -(L - μ)*D^2*4096*(m:ℝ)*(64^s)^2*8 * Real.sq_sqrt hm'.le

theorem level_gap (hm : 0 < m) (hL : 0 < L) (hδ : 0 < δ) (hhalf : 2*μ ≤ L)
    (s : ℕ) (hs : (4096:ℝ)^s < (D * Real.sqrt (L/δ) / m)^2 / 65536) :
    let r := D / Real.sqrt m / 64^s
    δ < ((L-μ)/(4096*m)*r)*r/8 := by
  intro r
  apply (mul_lt_mul_iff_of_pos_right (show (0:ℝ) < 4096^s by positivity)).mp
  rw [show ((L-μ)/(4096*m)*r)*r/8 * (4096:ℝ)^s = _
    from level_identity hm D μ L s]
  apply (mul_lt_mul_of_pos_left hs hδ).trans_le
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hhalf (show 0 ≤ δ*(m:ℝ)^2*D^2 by positivity)]

/-- Effective-dimension form. The quantity q can be any upper cutoff
satisfying μ q² ≤ L; for a convex objective take q ≥ max(n,2048). -/
theorem smooth_effective (hn : 0 < n) (hD : 0 < D) (hL : 0 < L) (hδ : 0 < δ)
    (hμ : 0 ≤ μ) (hq : 2048 ≤ q) (hcurv : μ*q^2 ≤ L) (hQ : 0 ≤ Q)
    (solve : SolvesSmooth ν P h Q μ L D δ) :
    1 + cost (min (n:ℝ) q) (D * Real.sqrt (L/δ)) ≤
      (1 + 2948400 * 2048)*(1+Q) := by
  let K := D * Real.sqrt (L/δ)
  by_cases hv : 2048 ≤ K
  · let m := dimension n K q 2048
    obtain ⟨hm,hmn,hmk,hmq,_⟩ :=
      dimension_spec hn (by norm_num : (1:ℝ) ≤ 2048) hv hq
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have ht : 2048 ≤ K / m := (le_div_iff₀ hm').mpr hmk
    let r0 := (K / m)^2 / 65536
    obtain ⟨hr,hu⟩ := smooth_ratio ht (le_refl r0)
    obtain ⟨S,hs,hS,hlevels⟩ := first_failure (show 1 < r0 by linarith)
    have hdim : μ * (2048*(m:ℝ))^2 ≤ L :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmq 2) hμ).trans hcurv
    have hhalf : 2*μ ≤ L := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2048) hq 2
      linarith only [hcurv,mul_le_mul_of_nonneg_left hh hμ,hμ]
    let p : Parameters m S := {
      μ := μ, L := L, R := D, δ := δ, hm := hm, hμ := hμ,
      hL := by linarith, hR := hD, hk := Data.dimension_cutoff hm hμ hdim
      levels := fun s => level_gap hm hL hδ hhalf s (hlevels s s.isLt) }
    let e := coordinates hmn
    have disc := masked_bound hm (p.ambient_masks e)
      (fun θ => solve (p.ambient e) θ (p.ambient_smooth e θ))
    exact from_disclosures hn (by norm_num) hv hq hQ hr hu hs hS disc
  · have hb : 0 < min (n:ℝ) q := lt_min (by positivity) (by linarith)
    apply coarse hb (by positivity) _ hQ
    change K ≤ _
    linarith

/-- Smooth convex row of Table 1, all positive scales and dimensions.
The additive one covers the regime where the initial output can suffice. -/
theorem smooth_convex (hn : 0 < n) (hD : 0 < D) (hL : 0 < L) (hδ : 0 < δ)
    (hQ : 0 ≤ Q) (solve : SolvesSmooth ν P h Q 0 L D δ) :
    1 + cost n (D * Real.sqrt (L/δ)) ≤ (1 + 2948400 * 2048)*(1+Q) := by
  have hh := smooth_effective hn hD hL hδ le_rfl (le_max_left 2048 (n:ℝ))
    (by simpa using hL.le) hQ solve
  rwa [min_eq_left (le_max_right _ _)] at hh

/-- Strongly convex row in the nested-cube regime. -/
theorem smooth_strong_large (hn : 0 < n) (hD : 0 < D) (hμ : 0 < μ)
    (hL : 0 < L) (hδ : 0 < δ) (hq : 2048 ≤ Real.sqrt (L/μ))
    (hQ : 0 ≤ Q) (solve : SolvesSmooth ν P h Q μ L D δ) :
    1 + cost (min (n:ℝ) (Real.sqrt (L/μ))) (D * Real.sqrt (L/δ)) ≤
      (1 + 2948400 * 2048)*(1+Q) := by
  apply smooth_effective hn hD hL hδ hμ.le hq _ hQ solve
  rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hμ.ne']

end Feasibility.Disclosure.Simulation
