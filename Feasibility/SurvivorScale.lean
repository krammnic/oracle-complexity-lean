import Feasibility.SurvivorPlane
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Explicit precision range for the surviving bodies
-/

noncomputable section
namespace Feasibility.Survivors
open MeasureTheory Real

def delta (l : ℝ) := Real.exp (-l/4)
def blocks (d : ℕ) (l : ℝ) := ⌊(d:ℝ)*l/64⌋₊
def calls (d : ℕ) (l α : ℝ) := ⌊α * min (d:ℝ) l⌋₊
def mass (d j : ℕ) := (1/2:ℝ)^d * (1/4:ℝ)^j

variable {d m j : ℕ} {l : ℝ}

theorem delta_pos (l : ℝ) : 0 < delta l := Real.exp_pos _

theorem small_delta (hd : 1 ≤ d) (hl : 8 * (log d + 6) ≤ l) :
    160 * d * delta l ≤ 1 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl' := log_nonneg hd'
  have h160 : 160 ≤ exp 8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (add_one_le_exp 1) 8
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact le_trans (by norm_num) h
  unfold delta
  calc
    _ ≤ exp 8 * exp (log d) * exp (-l/4) := by
      rw [exp_log (by linarith : 0 < (d:ℝ))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h160 (by positivity))
        (exp_pos _).le
    _ ≤ 1 := by rw [← exp_add, ← exp_add, exp_le_one_iff]; linarith

/-- Every prefix, including the last one, remains above the threshold
needed for the coordinate-plane argument. -/
theorem above_threshold (hd : 1 ≤ d) (hm : 2*m = d)
    (hl : 8 * (log d + 6) ≤ l) (hj : j ≤ blocks d l) :
    (√(d:ℝ) * delta l)^m < mass d j := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hl' : 0 < l := by linarith only [hl, log_nonneg hd']
  have hj' : (j:ℝ) ≤ d*l/64 :=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  have hm' : (m:ℝ) = d/2 := by
    have : 2 * (m:ℝ) = d := by exact_mod_cast hm
    linarith
  unfold mass delta
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_mul (by positivity) (by positivity), log_sqrt (by positivity), log_exp,
    log_mul (by positivity) (by positivity), log_pow,log_pow, one_div, one_div,
    log_inv, log_inv, hm']
  have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have h4 := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hl hd0.le,hd0,
    mul_nonneg hd0.le (log_nonneg hd'),mul_le_mul_of_nonneg_left h2 hd0.le,
    mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg j),hj']

end Feasibility.Survivors
