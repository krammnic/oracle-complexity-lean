import Feasibility.SimulationProfile

/-!
# Smooth strongly convex minimization when the two curvatures nearly coincide

A hidden sign at scale s costs a factor 512 (L+μ)/(L-μ) in interval length.
The additive constant in the logarithm is uniform for μ < L ≤ 2 μ.
-/
noncomputable section
namespace Feasibility.Transition
variable {D μ L δ Q a : ℝ}

/-- The stopping scale bounds the smooth accuracy parameter. -/
theorem cutoff (hD : 0 ≤ D) (hm : 0 < μ) (hl : μ < L) (hu : L ≤ 2*μ) (hd : 0 < δ)
    (ha : 0 < a) (s : ℕ) (h : μ/2 * (D/a^s)^2 ≤ δ) :
    D * Real.sqrt (L/δ) ≤ 2 * a^s := by
  have hp := hm.trans hl
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  rw [div_pow, ← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  rw [← mul_div_assoc,div_le_iff₀ hd]
  linarith only [h,mul_le_mul_of_nonneg_right hu (sq_nonneg D)]

theorem rate_of_hidden (hD : 0 ≤ D) (hm : 0 < μ) (hl : μ < L)
    (hu : L ≤ 2*μ) (hd : 0 < δ) (hQ : 0 ≤ Q)
    (disc : ∀ s : ℕ, δ < μ/2 * (D / (512*((L+μ)/(L-μ)))^s)^2 → (s:ℝ) ≤ 45*(1+Q)) :
    1 + max 0 (Real.log (D * Real.sqrt (L/δ))) / Real.log ((L+μ)/(L-μ)) ≤
      462*(1+Q) := by
  let ρ := (L+μ)/(L-μ)
  have hr : 2 ≤ ρ := (le_div_iff₀ (sub_pos.mpr hl)).mpr (by linarith)
  have hp : 0 < ρ := by linarith
  have hg : 0 < Real.log ρ := Real.log_pos (by linarith)
  have hb : Real.log 2 ≤ Real.log ρ := Real.log_le_log (by norm_num) hr
  have ha : Real.log (512*ρ) ≤ 10 * Real.log ρ := by
    rw [Real.log_mul (by norm_num) hp.ne',show (512:ℝ) = 2^9 by norm_num,Real.log_pow]
    norm_num
    linarith only [hb]
  let s := ⌊45*(1+Q)⌋₊+1
  have hs : 45*(1+Q) < (s:ℝ) := by
    simpa [s] using (Nat.lt_floor_add_one (45*(1+Q)))
  have hs' : (s:ℝ) ≤ 45*(1+Q)+1 := by
    simp only [s, Nat.cast_add,Nat.cast_one]
    exact add_le_add_right (Nat.floor_le (show 0 ≤ 45*(1+Q) by positivity)) _
  have hx := le_of_not_gt (fun h => (not_le_of_gt hs) (disc s h))
  have hk := cutoff hD hm hl hu hd (a := 512*ρ) (by positivity) s hx
  have hL := hm.trans hl
  have hm' : max 0 (Real.log (D * Real.sqrt (L/δ))) / Real.log ρ ≤ 1 + 10*s := by
    apply (div_le_iff₀ hg).mpr
    apply max_le (by positivity)
    rcases hD.eq_or_lt with hz|hz
    · rw [← hz, zero_mul,Real.log_zero]
      positivity
    have hh := Real.log_le_log (by positivity) hk
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),Real.log_pow] at hh
    linarith only [hh,hb,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) s)]
  change 1 + max 0 (Real.log (D * Real.sqrt (L/δ))) / Real.log ρ ≤ _
  linarith only [hm',hs',hQ]

end Feasibility.Transition
