import Feasibility.DeterminantState
import Feasibility.DeterminantRecenter

/-!
# Exact scalar secants of the fixed-reference gradient

For negative log terms the secant of the derivative is the reciprocal
product of the two slacks. The capped reciprocal contributes two cubic
denominators. These formulas remain defined when the endpoints coincide.
-/
noncomputable section
namespace Feasibility.Center
open Progress Endpoint
variable {b s t u r A σ : ℝ}

/-- The two inequalities express 1% relative error. -/
def Close (b s : ℝ) : Prop := 99/100*b ≤ s ∧ s ≤ 101/100*b

theorem Close.self (hb : 0 < b) : Close b b := by
  constructor <;> linarith

theorem Close.pos (hs : Close b s) (hb : 0 < b) : 0 < s :=
  (mul_pos (by norm_num) hb).trans_le hs.1

theorem Close.prod (hs : Close b s) (ht : Close b t) (hb : 0 < b) :
    (99/100)^2 * b^2 ≤ s*t ∧ s*t ≤ (101/100)^2 * b^2 := by
  rw [← mul_pow, ← mul_pow, sq, sq]
  exact ⟨mul_le_mul hs.1 ht.1 (by positivity) (hs.pos hb).le,
    mul_le_mul hs.2 ht.2 (ht.pos hb).le (by positivity)⟩

theorem Close.inv2 (hs : Close b s) (ht : Close b t) (hb : 0 < b) :
    (1/b^2)/2 ≤ 1/(s*t) ∧ 1/(s*t) ≤ 2*(1/b^2) := by
  have hp := hs.pos hb
  have hq := ht.pos hb
  have h := hs.prod ht hb
  constructor
  · rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h.2, sq_nonneg b]
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h.1, sq_nonneg b]

theorem Close.inv3 (hs : Close b s) (ht : Close b t) (hu : Close b u) (hb : 0 < b) :
    (1/b^3)/2 ≤ 1/(s*t*u) ∧ 1/(s*t*u) ≤ 2*(1/b^3) := by
  have hp := hs.pos hb
  have hq := ht.pos hb
  have hr := hu.pos hb
  have h := hs.prod ht hb
  have hlo := mul_le_mul h.1 hu.1 (by positivity) (by positivity)
  have hhi := mul_le_mul h.2 hu.2 hr.le (by positivity)
  constructor
  · rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hhi, show 0 ≤ b^3 by positivity]
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hlo, show 0 ≤ b^3 by positivity]

def rowSec (σ r s t : ℝ) :=
  (σ+c-c/4)*(1/(s*t)) + c/2*(1/((r+s)*(r+t)))

def capSec (A s t : ℝ) :=
  1/(s*t) + A*(1/(s*t*s)) + A*(1/(s*t*t))

def capK (A s : ℝ) := 1/s^2+2*A/s^3

theorem rowSec_eq (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (σ : ℝ) :
    coeff σ r s/s - coeff σ r t/t = rowSec σ r s t*(t-s) := by
  unfold rowSec coeff
  field_simp
  ring

theorem capSec_eq (hs : 0 < s) (ht : 0 < t) (A : ℝ) :
    (1+A/s)/s - (1+A/t)/t = capSec A s t*(t-s) := by
  unfold capSec
  field_simp
  ring

theorem capSec_same (A b : ℝ) : capSec A b b = capK A b := by
  unfold capSec capK
  ring

theorem capSec_bound (hs : Close b s) (ht : Close b t) (hb : 0 < b) (hA : 0 ≤ A) :
    capK A b / 2 ≤ capSec A s t ∧ capSec A s t ≤ 2*capK A b := by
  have h1 := hs.inv2 ht hb
  have h2 := hs.inv3 ht hs hb
  have h3 := hs.inv3 ht ht hb
  unfold capK capSec
  rw [show 2*A/b^3 = 2*A*(1/b^3) by ring]
  constructor
  · linarith only [h1.1,mul_le_mul_of_nonneg_left h2.1 hA,mul_le_mul_of_nonneg_left h3.1 hA]
  · linarith only [h1.2,mul_le_mul_of_nonneg_left h2.2 hA,mul_le_mul_of_nonneg_left h3.2 hA]

theorem capK_nonneg (hb : 0 < b) (hA : 0 ≤ A) : 0 ≤ capK A b := by
  unfold capK
  positivity

theorem rowSec_bound (hs : Close b s) (ht : Close b t) (hb : 0 < b) (hr : 0 < r)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    c/4 * (1/b^2) ≤ rowSec σ r s t ∧ rowSec σ r s t ≤ 4*(1/b^2) := by
  have hp := hs.pos hb
  have hq := ht.pos hb
  have h := hs.inv2 ht hb
  have hv : 1/((r+s)*(r+t)) ≤ 1/(s*t) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (le_add_of_nonneg_left hr.le) (le_add_of_nonneg_left hr.le)
      hq.le (by positivity)
  have hc := cpos
  have hl : c/2 ≤ σ + c - c/4 := by linarith only [hc,hσ]
  have hu : σ + c - c/4 + c/2 ≤ 2 := by unfold c; linarith only [hσ']
  unfold rowSec
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 hc.le,
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1/(s*t)),
      show 0 ≤ c/2*(1/((r+s)*(r+t))) by positivity]
  · linarith only [h.2, mul_le_mul_of_nonneg_left hv hc.le,
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/(s*t))]

end Feasibility.Center
