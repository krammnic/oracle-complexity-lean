import Feasibility.BlockCubeDensity

/-!
# Explicit scales for the cube experiment

A direct exponential choice of the separation scale avoids a real
root of dimension-dependent order. The grid bound accounts for the
number of descriptions, algebraic complexity of each description,
rounding to the grid, and the normalization of the matrix law.
-/
noncomputable section
namespace Feasibility.BlockWitness.Cube
open Real

variable {d n k B p v N : ℕ} {ℓ : ℝ}

def sep (ℓ : ℝ) := exp (-ℓ / 16)
def massFloor (d : ℕ) (ℓ : ℝ) := exp (-(d:ℝ)*ℓ/128)
def meshCount (ℓ : ℝ) := ⌈5 / exp (-ℓ/8)⌉₊

theorem precision (hd : 0 < d) (hl : 8192*(log d + 1) ≤ ℓ) :
    8192 ≤ ℓ := by
  linarith only [hl, log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)]

theorem large (hd : 0 < d) (hl : 8192*(log d + 1) ≤ ℓ) :
    256 * log 2 < (d:ℝ)^2 * ℓ := by
  have hp := precision hd hl
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  linarith only [hp, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_right (one_le_pow₀ hd' (n := 2)) (by linarith : 0 ≤ ℓ)]

theorem small_mesh (hd : 0 < d) (hl : 8192*(log d + 1) ≤ ℓ) :
    exp (-ℓ/8) ≤ 1/4 := by
  rw [show -ℓ/8 = -(ℓ/8) by ring, exp_neg, one_div]
  exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr
    (by linarith [precision hd hl,add_one_le_exp (ℓ/8)])

theorem sep_le (hd : 0 < d) (hl : 8192*(log d + 1) ≤ ℓ) :
    sep ℓ ≤ √(d:ℝ) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : sep ℓ ≤ 1 := exp_le_one_iff.mpr (by linarith [precision hd hl])
  exact hs.trans (le_sqrt_of_sq_le (by simpa using hd'))

theorem log_sep (h : d = 2*(n+1)) (hl : 8192*(log d + 1) ≤ ℓ) :
    log (2*((n+1 : ℕ):ℝ)/sep ℓ) ≤ ℓ/8 := by
  have hd : 0 < d := by omega
  have he : (d:ℝ) = 2*((n+1 : ℕ):ℝ) := by exact_mod_cast h
  rw [← he, sep, log_div (by positivity) (exp_pos _).ne', log_exp]
  linarith only [hl, precision hd hl]

theorem tube (h : d = 2*(n+1)) (hl : 8192*(log d + 1) ≤ ℓ) :
    2*((n+1 : ℕ):ℝ)*(1*((2*√(d:ℝ))^n*(2*sep ℓ)^(d-n))) ≤ massFloor d ℓ := by
  have hd : 0 < d := by omega
  have he : (d:ℝ) = 2*((n+1 : ℕ):ℝ) := by exact_mod_cast h
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdn : n ≤ d := by omega
  have hp := precision hd hl
  rw [← he, one_mul, massFloor, sep, ← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_mul (by norm_num) (by positivity), log_sqrt (by positivity),
    log_mul (by norm_num) (by positivity), log_exp, Nat.cast_sub hdn]
  have hlog := log_nonneg hd'
  have hld := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show (0:ℝ) < 2 by norm_num)) (Nat.cast_nonneg d)
  have ha := mul_le_mul_of_nonneg_right hd' hlog
  have hb := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ d by exact_mod_cast hdn) hlog
  have hc := mul_le_mul_of_nonneg_right (show 2*(n:ℝ) ≤ d by
    push_cast at he; linarith) (by linarith : 0 ≤ ℓ)
  linarith only [ha,hb,hc,hld,h2,(Nat.cast_nonneg d : (0:ℝ) ≤ d),hlog]

theorem mesh_pos (ℓ : ℝ) : 0 < meshCount ℓ := Nat.ceil_pos.mpr (by positivity)

theorem mesh_log (hl : 0 ≤ ℓ) :
    log (meshCount ℓ) ≤ log 6 + ℓ/8 := by
  have hle : (meshCount ℓ:ℝ) ≤ 6 * exp (ℓ/8) := by
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 5 / exp (-ℓ/8) by positivity)
    rw [show -ℓ/8 = -(ℓ/8) by ring, exp_neg, div_inv_eq_mul] at h
    unfold meshCount
    rw [show -ℓ/8 = -(ℓ/8) by ring, exp_neg, div_inv_eq_mul]
    linarith only [h, one_le_exp_iff.mpr (show 0 ≤ ℓ/8 by positivity)]
  have hg := log_le_log (Nat.cast_pos.mpr (mesh_pos ℓ)) hle
  rwa [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hg

theorem gridCount (hd : 0 < d) (hl : 8192*(log d + 1) ≤ ℓ)
    (hB : 0 < B) (hp : 0 < p)
    (hbudget : log B + (v:ℝ)*log (3*(p:ℝ)) ≤ (d:ℝ)^2*ℓ/1024)
    (hr : n+1 ≤ d) (hk : k ≤ 2*d^2)
    (hN : N ≤ B*(3*p)^v*(meshCount ℓ)^k) :
    N * ((2*(d:ℝ)^2)^(d^2)) * 6^(d^2+d*(n+1)) ≤
      exp ((d:ℝ)^2*ℓ/256 + k*ℓ/8) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hmesh := mesh_pos ℓ
  have hN' : (N:ℝ) ≤ B*(3*(p:ℝ))^v*(meshCount ℓ:ℝ)^k := by exact_mod_cast hN
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hN' (by positivity)) (by positivity))
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
    log_mul (x:=2) (y:=(d:ℝ)^2) (by norm_num) (by positivity), log_pow]
  have hm := mul_le_mul_of_nonneg_left
    (mesh_log (by linarith [precision hd hl] : 0 ≤ ℓ)) (Nat.cast_nonneg k)
  have ht := mul_le_mul_of_nonneg_left hl (sq_nonneg (d:ℝ))
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show (0:ℝ) < 2 by norm_num)) (sq_nonneg (d:ℝ))
  have hk' : k + (d^2 + d*(n+1)) ≤ 4*d^2 := by
    have h := Nat.mul_le_mul_left d hr
    nlinarith only [h,hk]
  have hk'' : ((k:ℝ) + ((d^2 + d*(n+1) : ℕ):ℝ)) ≤ 4*(d:ℝ)^2 := by exact_mod_cast hk'
  have hs := mul_le_mul_of_nonneg_right hk'' (log_nonneg (by norm_num : (1:ℝ) ≤ 6))
  have h6 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show (0:ℝ) < 6 by norm_num)) (sq_nonneg (d:ℝ))
  have hlog := mul_nonneg (sq_nonneg (d:ℝ)) (log_nonneg hd')
  push_cast at hs ⊢
  linarith only [hbudget,hm,ht,h2,hs,h6,hlog,sq_nonneg (d:ℝ)]

end Feasibility.BlockWitness.Cube
