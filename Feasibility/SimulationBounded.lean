import Feasibility.Intervals

/-! # Converting the nested interval count to the smooth lower profile -/
noncomputable section
namespace Feasibility.Intervals
open Profile
variable {n : ℕ} {D μ L δ Q : ℝ}

theorem cutoff (hD : 0 < D) (hm : 0 < μ) (hl : 2*μ ≤ L) (hd : 0 < δ)
    (s : ℕ) (h : μ/2 * (radius D s)^2 ≤ δ) :
    D * Real.sqrt (L/δ) ≤ 2 * Real.sqrt (L/μ) * 512^s := by
  have hp : 0 < L := by linarith
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  unfold radius at h
  rw [div_pow, ← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ hd hm]
  linarith only [mul_le_mul_of_nonneg_right h hp.le,
    show 0 ≤ L*δ*((512:ℝ)^s)^2 by positivity]

theorem bounded (hn : 0 < n) (hD : 0 < D) (hm : 0 < μ) (hl : 2*μ ≤ L) (hd : 0 < δ)
    (hq : Real.sqrt (L/μ) ≤ 2048) (hQ : 0 ≤ Q)
    (disc : ∀ s : ℕ, δ < μ/2 * (radius D s)^2 → (s:ℝ) ≤ 45*(1+Q)) :
    1 + cost (min (n:ℝ) (Real.sqrt (L/μ))) (D * Real.sqrt (L/δ)) ≤
      1000000000000*(1+Q) := by
  let s := ⌊45*(1+Q)⌋₊+1
  have hs : 45*(1+Q) < (s:ℝ) := by
    simpa [s] using (Nat.lt_floor_add_one (45*(1+Q)))
  have hs' : (s:ℝ) ≤ 45*(1+Q)+1 := by
    simp only [s, Nat.cast_add,Nat.cast_one]
    exact add_le_add_right (Nat.floor_le (show 0 ≤ 45*(1+Q) by positivity)) _
  have hg := le_of_not_gt (fun h => (not_le_of_gt hs) (disc s h))
  have hk := cutoff hD hm hl hd s hg
  have hp : 0 < L := by linarith
  let b := min (n:ℝ) (Real.sqrt (L/μ))
  let K := D*Real.sqrt (L/δ)
  have hlo : 1 ≤ b := by
    refine le_min (by exact_mod_cast hn) ?_
    apply (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity),one_pow,le_div_iff₀ hm]
    linarith
  have hb : b ≤ 2048 := (min_le_right _ _).trans hq
  have hk' : 1 + K/b ≤ 4097 * (512:ℝ)^s := by
    have hu := div_le_self (show 0 ≤ K by unfold K; positivity) hlo
    have hpow : 1 ≤ (512:ℝ)^s := one_le_pow₀ (by norm_num)
    change K ≤ _ at hk
    linarith only [hu,hpow,hk,mul_le_mul_of_nonneg_right hq
      (show 0 ≤ (512:ℝ)^s by positivity)]
  have hb' : 0 < b := zero_lt_one.trans_le hlo
  have Kp : 0 < K := by unfold K; positivity
  have hlog := Real.log_le_log (by positivity : 0 < 1+K/b) hk'
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hlog
  have hl' : Real.log (1+K/b) ≤ 4096 + 511*s := by
    linarith only [hlog,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4097),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<512))
        (Nat.cast_nonneg (α := ℝ) s)]
  change 1 + b * Real.log (1+K/b) ≤ _
  have hc := (mul_le_mul_of_nonneg_left hl' hb'.le).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))
  linarith only [hc,hs',hQ]

end Feasibility.Intervals
