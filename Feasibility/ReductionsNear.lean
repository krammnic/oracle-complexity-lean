import Feasibility.ReductionsAcceleration

/-!
# Exact gradient contraction for close curvatures (Appendix A.3)

Shift by the known strong convexity quadratic. The shifted objective
has a quadratic upper model of curvature L-μ. Apply the descent lemma
to the shifted objective minus a supporting affine function. This gives
the two-point inequality behind the sharp factor (L-μ)/(L+μ).
-/

noncomputable section
namespace Feasibility.Reductions.Near

open scoped RealInnerProductSpace
open Set Acceleration Iteration
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {μ L D K δ : ℝ} {u : X} {f : X → ℝ} {G : X → X}

def shift (f : X → ℝ) (μ : ℝ) (x : X) := f x - μ/2*‖x‖^2

def field (G : X → X) (μ : ℝ) (x : X) := G x - μ • x

theorem derivative (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hμ : 0 < μ) (x : X) :
    HasFDerivAt (shift f μ) (innerSL ℝ (field G μ x)) x := by
  have hq : HasFDerivAt (fun z : X => μ/2*‖z‖^2) (innerSL ℝ (μ • x)) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε/(μ+1),by positivity,?_⟩
    intro z hz
    rw [dist_zero_right,lt_div_iff₀ (by positivity : 0 < μ+1)] at hz
    change ‖μ/2*‖x+z‖^2 - μ/2*‖x‖^2 - ⟪μ • x,z⟫‖ ≤ ε*‖z‖
    rw [norm_add_sq_real,real_inner_smul_left]
    have he : μ/2*(‖x‖^2+2*⟪x,z⟫+‖z‖^2)-μ/2*‖x‖^2-μ*⟪x,z⟫ = μ/2*‖z‖^2 := by ring
    rw [he, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hb : μ/2*‖z‖ ≤ ε := by
      linarith only [hz,norm_nonneg z,mul_nonneg hμ.le (norm_nonneg z)]
    linarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg z)]
  rw [field,map_sub]
  exact (hf x).sub hq

theorem shift_upper (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hL : ∀ x y, ‖G x - G y‖ ≤ L*‖x-y‖) (x a : X) (μ : ℝ) :
    shift f μ (x+a) ≤ shift f μ x + ⟪field G μ x,a⟫ + (L-μ)/2*‖a‖^2 := by
  unfold shift field
  rw [norm_add_sq_real, inner_sub_left, real_inner_smul_left]
  linarith only [upper hf hL x a]

/-- Subtract the supporting plane at y. A single descent step from x
cannot achieve a value below the shifted minimum at y. -/
theorem one_side (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ (shift f μ)) (hL : ∀ x y, ‖G x - G y‖ ≤ L*‖x-y‖)
    (hμ : 0 < μ) (hlt : μ < L) (x y : X) :
    shift f μ y + ⟪field G μ y,x-y⟫ + ‖field G μ x-field G μ y‖^2/(2*(L-μ)) ≤
      shift f μ x := by
  let R := fun z => shift f μ z - ⟪field G μ y,z-y⟫
  let g := field G μ x-field G μ y
  have hr (a : X) : R (x+a) ≤ R x + ⟪g,a⟫ + (L-μ)/2 * ‖a‖^2 := by
    unfold R g
    rw [add_sub_right_comm,inner_add_right,inner_sub_left]
    linarith only [shift_upper hf hL x a μ]
  have h := Smooth.descent (sub_pos.mpr hlt) hr
  have hl (z : X) : shift f μ y ≤ R z := by
    exact le_sub_iff_add_le.mpr (support (derivative hf hμ) hc y z)
  have he := (hl _).trans h
  unfold R g at he
  linarith only [he]

/-- Two-point interpolation inequality in the original coordinates. -/
theorem interpolation (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ (shift f μ)) (hL : ∀ x y, ‖G x - G y‖ ≤ L*‖x-y‖)
    (hμ : 0 < μ) (hlt : μ < L) (x y : X) :
    ‖G x-G y‖^2 + L*μ*‖x-y‖^2 ≤ (L+μ)*⟪G x-G y,x-y⟫ := by
  have h1 := one_side hf hc hL hμ hlt x y
  have h2 := one_side hf hc hL hμ hlt y x
  rw [norm_sub_rev (field G μ y),← neg_sub x y,inner_neg_right] at h2
  have h3 : ‖field G μ x-field G μ y‖^2/(2*(L-μ)) ≤
      ⟪field G μ x-field G μ y,x-y⟫/2 := by
    rw [inner_sub_left]
    linarith only [h1,h2]
  have h4 := (div_le_iff₀ (by linarith : 0 < 2*(L-μ))).mp h3
  have he : field G μ x-field G μ y = (G x-G y)-μ • (x-y) := by
    unfold field
    rw [smul_sub]
    abel
  rw [he, inner_sub_left, norm_sub_sq_real, real_inner_smul_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos hμ] at h4
  linarith only [h4]

def step (G : X → X) (L μ : ℝ) (x : X) := x - (2/(L+μ)) • G x

theorem contraction (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ (shift f μ)) (hL : ∀ x y, ‖G x - G y‖ ≤ L*‖x-y‖)
    (hμ : 0 < μ) (hlt : μ < L) (x y : X) :
    ‖step G L μ x-step G L μ y‖ ≤ (L-μ)/(L+μ) * ‖x-y‖ := by
  have hp := hμ.trans hlt
  have hd := sub_pos.mpr hlt
  have he : step G L μ x-step G L μ y = (x-y)-(2/(L+μ)) • (G x-G y) := by
    unfold step
    rw [smul_sub]
    abel
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,norm_sub_sq_real,real_inner_smul_right,real_inner_comm (G x-G y) _,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hid (a b c : ℝ) : (L+μ)^2 *
      (a^2-2*(2/(L+μ)*b)+(2/(L+μ)*c)^2 - ((L-μ)/(L+μ)*a)^2) =
      4*(c^2+L*μ*a^2-(L+μ)*b) := by field_simp; ring
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < (L+μ)^2)
  rw [hid]
  linarith only [interpolation hf hc hL hμ hlt x y]

theorem stationary (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hL : ∀ x y, ‖G x - G y‖ ≤ L*‖x-y‖) (hp : 0 < L)
    (hmin : ∀ x, f u ≤ f x) : G u = 0 := by
  have hh := (hmin _).trans (Smooth.descent hp (upper hf hL u))
  have hz : ‖G u‖^2/(2*L) ≤ 0 := by linarith only [hh]
  have hw := (div_le_iff₀ (by positivity : 0 < 2*L)).mp hz
  exact norm_eq_zero.mp (by nlinarith only [hw])

theorem gap (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hL : ∀ x y, ‖G x - G y‖ ≤ L*‖x-y‖) (hp : 0 < L)
    (hmin : ∀ x, f u ≤ f x) (x : X) : f x - f u ≤ L/2*‖x-u‖^2 := by
  have hu := upper hf hL u (x-u)
  rw [add_sub_cancel, stationary hf hL hp hmin, inner_zero_left] at hu
  linarith only [hu]

/-- At coincident curvatures the shifted function is affine. The first
gradient step is a global minimizer even without a supplied minimizer. -/
theorem equal (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ (shift f L)) (hL : ∀ x y, ‖G x - G y‖ ≤ L*‖x-y‖)
    (hp : 0 < L) (x : X) : ∀ y, f (x-L⁻¹ • G x) ≤ f y := by
  intro y
  have hl := support (derivative hf hp) hc x y
  unfold shift field at hl
  rw [inner_sub_left,real_inner_smul_left] at hl
  have he : ‖y‖^2 = ‖x‖^2 + 2*⟪x,y-x⟫ + ‖y-x‖^2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real x (y-x)
  rw [he] at hl
  have hl' : f x + ⟪G x,y-x⟫ + L/2*‖y-x‖^2 ≤ f y := by linarith only [hl]
  have hsq := sq_nonneg ‖(y-x)+L⁻¹ • G x‖
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm (G x) _,norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)] at hsq
  have hi : L/2*(‖y-x‖^2+2*(L⁻¹*⟪G x,y-x⟫)+(L⁻¹*‖G x‖)^2) =
      L/2*‖y-x‖^2 + ⟪G x,y-x⟫ + ‖G x‖^2/(2*L) := by field_simp; ring
  exact (Smooth.descent hp (upper hf hL x)).trans
    (by linarith only [hl',hi,mul_nonneg (by positivity : 0 ≤ L/2) hsq])

/-- One gradient evaluation at every iteration. -/
def run (G : X → X) (L μ : ℝ) (o : X) : ℕ → X
  | 0 => o
  | i+1 => step G L μ (run G L μ o i)

theorem run_distance (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ (shift f μ)) (hL : ∀ x y, ‖G x - G y‖ ≤ L*‖x-y‖)
    (hμ : 0 < μ) (hlt : μ < L) (hmin : ∀ x, f u ≤ f x)
    (o : X) (hD : ‖o-u‖ ≤ D) (i : ℕ) :
    ‖run G L μ o i-u‖ ≤ ((L-μ)/(L+μ))^i * D := by
  have hp := hμ.trans hlt
  have hd := sub_pos.mpr hlt
  have hu : step G L μ u = u := by rw [step, stationary hf hL hp hmin, smul_zero, sub_zero]
  induction i with
  | zero => simpa only [run,pow_zero,one_mul] using hD
  | succ k ih =>
    have hh := contraction hf hc hL hμ hlt (run G L μ o k) u
    rw [hu] at hh
    rw [run,pow_succ',mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left ih (by positivity))

def count (L μ K : ℝ) := budget (max 0 (Real.log K) / Real.log ((L+μ)/(L-μ)))

/-- The budget is stated directly in the public scale K. The recurrence
needs only this integer bound, so no logarithms are used in a step. -/
theorem count_spec (hμ : 0 < μ) (hlt : μ < L) (hK : 0 ≤ K) :
    ((L-μ)/(L+μ))^(count L μ K) * K ≤ 1 ∧
    (count L μ K : ℝ) ≤ 1 + max 0 (Real.log K) / Real.log ((L+μ)/(L-μ)) := by
  let R := (L+μ)/(L-μ)
  have hd := sub_pos.mpr hlt
  have hR : 1 < R := (one_lt_div hd).mpr (by linarith)
  have hp : 0 < R := zero_lt_one.trans hR
  have hl := Real.log_pos hR
  have hv : 0 ≤ max 0 (Real.log K) / Real.log R :=
    div_nonneg (le_max_left _ _) hl.le
  constructor
  · rcases hK.eq_or_lt with he|hk
    · rw [← he,mul_zero]
      exact zero_le_one
    have hu : K ≤ R^(count L μ K) := by
      apply (Real.log_le_log_iff hk (by positivity)).mp
      rw [Real.log_pow]
      exact (le_max_right _ _).trans ((div_lt_iff₀ hl).mp (budget_gt _)).le
    rw [show (L-μ)/(L+μ) = R⁻¹ by unfold R; rw [inv_div],inv_pow]
    exact (inv_mul_le_iff₀ (by positivity : 0 < R^(count L μ K))).mpr
      (by rw [mul_one]; exact hu)
  · rw [add_comm]
    exact budget_le hv

/-- Uniform for all 0 < μ < L, and the sharp upper query profile of
Appendix A.3 when 1 < L/μ < 2. -/
theorem near (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ (shift f μ)) (hL : ∀ x y, ‖G x - G y‖ ≤ L*‖x-y‖)
    (hμ : 0 < μ) (hlt : μ < L) (hmin : ∀ x, f u ≤ f x)
    (o : X) (hD : ‖o-u‖ ≤ D) (hδ : 0 < δ) :
    let K := D*Real.sqrt (L/δ)
    let N := count L μ K
    f (run G L μ o N) - f u ≤ δ ∧
    (N : ℝ) ≤ 1 + max 0 (Real.log K) / Real.log ((L+μ)/(L-μ)) := by
  let K := D*Real.sqrt (L/δ)
  let N := count L μ K
  let x := run G L μ o N
  have hd := (norm_nonneg _).trans hD
  have hp := hμ.trans hlt
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨hl,hn⟩ := count_spec hμ hlt hk
  refine ⟨?_,hn⟩
  have hb : ‖x-u‖ * Real.sqrt (L/δ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (run_distance hf hc hL hμ hlt hmin o hD N)
      (Real.sqrt_nonneg _)).trans ?_
    rw [mul_assoc]
    exact hl
  have hs := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,Real.sq_sqrt (by positivity),←mul_div_assoc,one_pow] at hs
  have hc' := (div_le_iff₀ hδ).mp hs
  exact (gap hf hL hp hmin x).trans (by linarith only [hc',hδ])

/-- Arithmetic stopping rule. Start at K and multiply by the contraction
factor until the result is at most one. Logarithms enter only the proof
of the number of multiplications. -/
def scale (r K : ℝ) : ℕ → ℝ
  | 0 => K
  | i+1 => r * scale r K i

theorem scale_eq (r K : ℝ) (i : ℕ) : scale r K i = r^i * K := by
  induction i with
  | zero => simp [scale]
  | succ k ih => rw [scale,ih,pow_succ',mul_assoc]

theorem terminates (hμ : 0 < μ) (hlt : μ < L) (hK : 0 ≤ K) :
    ∃ i : ℕ, scale ((L-μ)/(L+μ)) K i ≤ 1 :=
  ⟨count L μ K, (scale_eq _ _ _).trans_le (count_spec hμ hlt hK).1⟩

/-- This public-parameter stopping time is the first passing test.
It has no input from a minimizer or its value. -/
def first (hμ : 0 < μ) (hlt : μ < L) (hK : 0 ≤ K) : ℕ :=
  Nat.find (terminates hμ hlt hK)

theorem first_spec (hμ : 0 < μ) (hlt : μ < L) (hK : 0 ≤ K) :
    let N := first hμ hlt hK
    (∀ i < N, 1 < scale ((L-μ)/(L+μ)) K i) ∧
    scale ((L-μ)/(L+μ)) K N ≤ 1 ∧ N ≤ count L μ K := by
  refine ⟨fun i hi => lt_of_not_ge (Nat.find_min (terminates hμ hlt hK) hi),
    Nat.find_spec (terminates hμ hlt hK), Nat.find_min' (terminates hμ hlt hK) ?_⟩
  rw [scale_eq]
  exact (count_spec hμ hlt hK).1

/-- Accuracy for the logarithm-free stopping rule with exactly one
gradient query per update. -/
theorem first_accuracy (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ (shift f μ)) (hL : ∀ x y, ‖G x - G y‖ ≤ L*‖x-y‖)
    (hμ : 0 < μ) (hlt : μ < L) (hmin : ∀ x, f u ≤ f x)
    (o : X) (hD : ‖o-u‖ ≤ D) (hδ : 0 < δ)
    (hK : 0 ≤ K) (he : K = D*Real.sqrt (L/δ)) :
    let N := first hμ hlt hK
    f (run G L μ o N) - f u ≤ δ ∧
    (N : ℝ) ≤ 1 + max 0 (Real.log K) / Real.log ((L+μ)/(L-μ)) := by
  let N := first hμ hlt hK
  have hp := hμ.trans hlt
  obtain ⟨_,hs,hn⟩ := first_spec hμ hlt hK
  refine ⟨?_, (Nat.cast_le.mpr hn).trans (count_spec hμ hlt hK).2⟩
  have hb : ‖run G L μ o N-u‖ * Real.sqrt (L/δ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (run_distance hf hc hL hμ hlt hmin o hD N)
      (Real.sqrt_nonneg _)).trans ?_
    rw [mul_assoc, ← he, ← scale_eq]
    exact hs
  have hh := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,Real.sq_sqrt (by positivity),←mul_div_assoc,one_pow] at hh
  have hc' := (div_le_iff₀ hδ).mp hh
  exact (gap hf hL hp hmin _).trans (by linarith only [hc',hδ])

end Feasibility.Reductions.Near
