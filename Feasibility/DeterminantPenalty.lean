import Feasibility.Progress

/-!
# Scalar remainder estimates for the comparison argument

Write each row penalty as a sum of two negative logarithms and a constant.
A square-root bound controls the log remainder even for a long step.
The cap-free case uses U = h = h' = 1 and A = 0.
-/

noncomputable section
namespace Feasibility.Endpoint

open Progress

variable {x y r s t D σ ρ U A : ℝ}

/-- Relative slack change. -/
def rel (s t : ℝ) : ℝ := t / s - 1

/-- Curvature retained at distance D in the center metric. -/
def rateAt (D : ℝ) : ℝ := c / (8 * (1 + D))

theorem log_remainder (hx : 0 < x) (hD : 0 ≤ D) (h : x - 1 ≤ D) :
    (x - 1)^2 / (4 * (1 + D)) ≤ x - 1 - Real.log x := by
  let a := Real.sqrt x
  have ha : a^2 = x := Real.sq_sqrt hx.le
  have hb : (a + 1)^2 ≤ 4 * (1 + D) := by
    nlinarith only [ha, h, hD, sq_nonneg (a - 1)]
  have he : (x - 1)^2 = (a - 1)^2 * (a + 1)^2 := by rw [← ha]; ring
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at hl
  change Real.log x / 2 ≤ a - 1 at hl
  calc
    _ ≤ (a - 1)^2 := (div_le_iff₀ (by positivity)).mpr
      (he.le.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))
    _ ≤ _ := by linarith only [ha, hl]

theorem rel_remainder (hs : 0 < s) (ht : 0 < t) (hD : 0 ≤ D) (h : rel s t ≤ D) :
    (rel s t)^2 / (4 * (1 + D)) ≤ rel s t - (Real.log t - Real.log s) := by
  rw [← Real.log_div ht.ne' hs.ne']
  exact log_remainder (div_pos ht hs) hD h

theorem rel_log (hs : 0 < s) (ht : 0 < t) :
    Real.log t - Real.log s ≤ rel s t := by
  rw [← Real.log_div ht.ne' hs.ne']
  exact Real.log_le_sub_one_of_pos (div_pos ht hs)

/-- Penalty ψ(-log s + log r). -/
def psi (r s : ℝ) : ℝ :=
  2 * Real.log (Real.cosh ((Real.log r - Real.log s) / 2))

theorem psi_formula (hr : 0 < r) (hs : 0 < s) :
    psi r s = 2 * Real.log (r + s) - 2 * Real.log 2 - Real.log r - Real.log s := by
  let x := (Real.log r - Real.log s) / 2
  have h : Real.cosh x * Real.exp x = (r + s) / (2 * s) := by
    rw [Real.cosh_eq, div_mul_eq_mul_div, add_mul, ← Real.exp_add, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, show x + x = Real.log r - Real.log s by unfold x; ring,
      Real.exp_sub, Real.exp_log hr, Real.exp_log hs]
    field_simp
    exact Or.inl (mul_comm _ _)
  have he := congrArg Real.log h
  rw [Real.log_mul (Real.cosh_pos _).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hs.ne'] at he
  unfold psi
  unfold x at he
  linarith only [he]

theorem psi_nonneg (r s : ℝ) : 0 ≤ psi r s := by
  let x := (Real.log r - Real.log s) / 2
  have h : 1 ≤ Real.cosh x := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hx := Real.exp_pos x
    have hc := mul_inv_cancel₀ hx.ne'
    apply le_of_mul_le_mul_left _ hx
    nlinarith only [hc, sq_nonneg (Real.exp x - 1)]
  exact mul_nonneg (by norm_num) (Real.log_nonneg h)

/-- The row's whole contribution, excluding the fixed reference determinant
and the cardinality penalty. -/
def row (σ ρ r s : ℝ) : ℝ :=
  σ * (-Real.log s - -Real.log r) - c / 4 * psi r s - c * Real.log (s / ρ)

/-- Directional linear term of a row at slack s, toward t. -/
def slope (σ r s t : ℝ) : ℝ :=
  -(σ + c - c / 4) * rel s t - (c / 2) * rel (r + s) (r + t)

theorem row_growth (hσ : 0 ≤ σ) (hρ : 0 < ρ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hD : 0 ≤ D) (hd : rel s t ≤ D) :
    row σ ρ r s + slope σ r s t + rateAt D * (rel s t)^2 ≤ row σ ρ r t := by
  have hc := cpos
  have h := rel_remainder hs ht hD hd
  have h' := rel_log (add_pos hr hs) (add_pos hr ht)
  let a := σ + c - c / 4
  have ha : c / 2 ≤ a := by unfold a; linarith only [hσ, hc]
  have h1 : rateAt D * (rel s t)^2 ≤ a * (rel s t - (Real.log t - Real.log s)) := by
    calc
      _ = c / 2 * ((rel s t)^2 / (4 * (1+D))) := by unfold rateAt; field_simp; left; ring
      _ ≤ _ := mul_le_mul ha h (by positivity) (le_trans (by positivity) ha)
  unfold a at h1
  unfold row slope
  rw [psi_formula hr hs, psi_formula hr ht, Real.log_div hs.ne' hρ.ne',
    Real.log_div ht.ne' hρ.ne']
  linarith only [h1, mul_le_mul_of_nonneg_left h' hc.le]

theorem row_comparison (σ : ℝ) (hρ : 0 < ρ) (h : ρ ≤ s) (r : ℝ) :
    row σ ρ r s ≤ σ * (-Real.log s - -Real.log r) := by
  have hc := cpos
  unfold row
  have hl := Real.log_nonneg ((one_le_div hρ).mpr h)
  exact (sub_le_self _ (mul_nonneg hc.le hl)).trans
    (sub_le_self _ (mul_nonneg (by positivity) (psi_nonneg _ _)))

/-- The nonpositive comparison contribution of a tangent left by a deleted row. -/
theorem deleted_tangent (hρ : 0 < ρ) (hr : 0 < r) (hs : 0 < s) (h : ρ ≤ t) :
    row 0 ρ r s + slope 0 r s t ≤ 0 := by
  let b := |rel s t|
  have hb : 0 ≤ b := abs_nonneg _
  have hg := row_growth le_rfl hρ hr hs (hρ.trans_le h) hb (le_abs_self _)
  have hc := cpos
  have h0 : 0 ≤ rateAt b := by unfold rateAt; positivity
  have he := row_comparison 0 hρ h r
  rw [zero_mul] at he
  exact (le_add_of_nonneg_right (mul_nonneg h0 (sq_nonneg _))).trans (hg.trans he)

def cap (U A s : ℝ) : ℝ := Real.log (U / s) + A / s

def capSlope (A s t : ℝ) : ℝ := -(1 + A / s) * rel s t

def capMetric (A s t : ℝ) : ℝ := (1 + 2 * (A / s)) * (rel s t)^2

theorem cap_metric_eq (hs : 0 < s) (t A : ℝ) :
    capMetric A s t = (1 / s ^ 2 + 2 * A / s ^ 3) * (t - s)^2 := by
  unfold capMetric rel
  field_simp
  ring

theorem cap_metric_lower (hs : 0 < s) (hA : 0 ≤ A) (t : ℝ) :
    (rel s t)^2 ≤ capMetric A s t := by
  unfold capMetric
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity))

theorem rate_nonneg (hD : 0 ≤ D) : 0 ≤ rateAt D := by
  have hc := cpos
  unfold rateAt
  positivity

theorem rate_le (hD : 0 ≤ D) : rateAt D ≤ 1 / 2 := by
  unfold rateAt c
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem cap_growth (hU : 0 < U) (hA : 0 ≤ A) (hs : 0 < s) (ht : 0 < t)
    (hD : 0 ≤ D) (hd : rel s t ≤ D) :
    cap U A s + capSlope A s t + rateAt D * capMetric A s t ≤ cap U A t := by
  have hl := rel_remainder hs ht hD hd
  have hc : c ≤ 1 := by norm_num [c]
  have h1 : rateAt D * (rel s t)^2 ≤ (rel s t)^2 / (4 * (1+D)) := by
    rw [rateAt, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ (rel s t)^2 * (1+D) by positivity),
      show 0 ≤ (rel s t)^2 * (1+D) by positivity]
  have h2 : 2 * rateAt D * (rel s t)^2 ≤ (rel s t)^2 / (t / s) := by
    have hh : t / s ≤ 1 + D := by unfold rel at hd; linarith
    have hlt := div_le_div_of_nonneg_left (sq_nonneg (rel s t)) (div_pos ht hs) hh
    refine le_trans ?_ hlt
    have he : (rel s t)^2 / (1 + D) = 4 * ((rel s t)^2 / (4 * (1 + D))) := by
      field_simp
      ring
    rw [he]
    linarith only [h1, mul_nonneg (rate_nonneg hD) (sq_nonneg (rel s t))]
  have hid : A / t = A / s - A / s * rel s t + A / s * ((rel s t)^2 / (t / s)) := by
    unfold rel
    field_simp
    ring
  unfold cap capSlope capMetric
  rw [Real.log_div hU.ne' hs.ne', Real.log_div hU.ne' ht.ne']
  linarith only [h1, hl, hid, mul_le_mul_of_nonneg_left h2 (div_nonneg hA hs.le)]

/-- A global form of the endpoint error. No local-ball or chord hypothesis
is needed because the curvature charge interpolates over the whole ray. -/
theorem center_error (hD : 0 ≤ D) :
    -(4*ξ^2/c) ≤ -ξ*D + rateAt D * D^2 := by
  have hc := cpos
  by_cases hd : D ≤ 1
  · have hh : c / 16 ≤ rateAt D := by
      rw [rateAt, le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hd hc.le]
    exact (lower_quadratic D).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) _)
  · have hh : ξ ≤ c / 16 := by norm_num [ξ, c]
    have hx : c / 16 * D ≤ rateAt D * D^2 := by
      rw [rateAt, div_mul_eq_mul_div c (8*(1+D)), le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hd) (mul_nonneg hc.le hD)]
    linarith only [hx, mul_le_mul_of_nonneg_right hh hD, show 0 ≤ 4*ξ^2/c by positivity]

end Feasibility.Endpoint
