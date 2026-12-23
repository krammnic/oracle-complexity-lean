import Feasibility.BlockCubeRegime
import Feasibility.GateCircuit

/-!
# Counting finite paths and lifted circuit descriptions

The larger label for a reply can name a coordinate, a prior table point
or an earlier query. A description instead stores an operand slot in a
bounded circuit, independent of all real parameter values. Counts are
derived from finite encodings, allowing arbitrary unreachable codes.
-/
noncomputable section
namespace Feasibility.BlockWitness.Cube
open Real Survivors

variable {d q C labels B : ℕ} {ℓ : ℝ}

abbrev Pattern (d q C : ℕ) (ℓ : ℝ) :=
  (Fin (d*q) → Fin C) × (Fin q → Fin C × Fin (alphabet d q ℓ))

abbrev Description (d C : ℕ) := (Fin d → Bool) ×
  (Fin (C*d^2) → Fin C × (Fin C → Fin (C*d^2)))

theorem pattern_card (d q C : ℕ) (ℓ : ℝ) :
    Fintype.card (Pattern d q C ℓ) = C^(d*q)*(C*alphabet d q ℓ)^q := by
  simp only [Pattern,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

theorem description_card (d C : ℕ) :
    Fintype.card (Description d C) = 2^d*(C*(C*d^2)^C)^(C*d^2) := by
  simp only [Description,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

/-- The bit mask for the coordinate plane is included. Each finite gate
certificate is counted in the operation alphabet. -/
theorem circuit_count {σ ι : Type} [Fintype σ] [Fintype ι] {m a D N : ℕ}
    (hC : 0 < C) (hd : 0 < d) (har : a ≤ C)
    (hops : Fintype.card ι * (m*(D*(2*3^m))) ≤ C)
    (hw : Fintype.card σ + N ≤ C*d^2) :
    Fintype.card ((Fin d → Bool) × (Gate.Circuit σ ι N a × (Fin N → Gate.Code m D))) ≤
      Fintype.card (Description d C) := by
  rw [description_card, Fintype.card_prod,Gate.description_count,
    Fintype.card_fun, Fintype.card_fin,Fintype.card_bool]
  apply Nat.mul_le_mul_left
  have hbase : Fintype.card ι * (Fintype.card σ + N)^a * (m*(D*(2*3^m))) ≤
      C*(C*d^2)^C := by
    rw [mul_right_comm]
    exact Nat.mul_le_mul hops ((Nat.pow_le_pow_left hw _).trans
      (Nat.pow_le_pow_right (by positivity) har))
  exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) (by omega))

def allowance (C : ℕ) := 8*(C:ℝ)^3

theorem allowance_ge (hC : 0 < C) : 3*(C:ℝ) ≤ allowance C := by
  have h : (1:ℝ) ≤ C := by exact_mod_cast hC
  unfold allowance
  linarith only [h, pow_le_pow_right₀ h (show 1 ≤ 3 by decide),pow_one (C:ℝ)]

theorem allowance_one (hC : 0 < C) : 1 ≤ allowance C := by
  linarith only [allowance_ge hC, (show (1:ℝ) ≤ C by exact_mod_cast hC)]

theorem path_log (hd : 0 < d) (hC : 0 < C) (ht : 0 < labels)
    (he : labels ≤ Fintype.card (Pattern d q C ℓ)) :
    log labels ≤ allowance C*(d*(q:ℝ)+q*log (alphabet d q ℓ)) := by
  have ha : 0 < alphabet d q ℓ := by unfold alphabet; omega
  have hw := log_nonneg (show (1:ℝ) ≤ alphabet d q ℓ by exact_mod_cast ha)
  rw [pattern_card] at he
  have h := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr ht) (Nat.cast_le.mpr he)
  push_cast at h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (by positivity) (by positivity)] at h
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < (C:ℝ) by positivity)) (show 0 ≤ (d:ℝ)*q by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < (C:ℝ) by positivity)) (Nat.cast_nonneg q)
  have h₃ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ d by exact_mod_cast hd)
    (show 0 ≤ (C:ℝ)*q by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (allowance_ge hC)
    (show 0 ≤ (d:ℝ)*q by positivity)
  have h₅ := mul_le_mul_of_nonneg_right (allowance_one hC)
    (show 0 ≤ (q:ℝ)*log (alphabet d q ℓ) by positivity)
  push_cast at h
  linarith only [h,h₁,h₂,h₃,h₄,h₅,show 0 ≤ (q:ℝ) by positivity,
    show 0 ≤ (d:ℝ)*q by positivity,show 0 ≤ (C:ℝ)*q by positivity]

theorem desc_base (hC : 0 < C) (hd : 0 < d) :
    log C + (C:ℝ)*log (C*(d:ℝ)^2) ≤ 4*(C:ℝ)^2*(log d+1) := by
  rw [log_mul (by positivity) (by positivity),log_pow]
  have hc : (1:ℝ) ≤ C := by exact_mod_cast hC
  have h₁ := log_le_sub_one_of_pos (show (0:ℝ) < C by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg C)
  have h₃ : (C:ℝ) ≤ (C:ℝ)^2 := by nlinarith
  have h₄ := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have h₅ := mul_le_mul_of_nonneg_right h₃ h₄
  norm_num
  linarith only [hc,h₁,h₂,h₃,h₄,h₅,mul_nonneg (sq_nonneg (C:ℝ)) h₄]

theorem description_log (hd : 0 < d) (hC : 0 < C) (hB : 0 < B)
    (he : B ≤ Fintype.card (Description d C)) :
    log B ≤ allowance C*(d:ℝ)^2*(log d+1) := by
  rw [description_card] at he
  have h := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hB) (Nat.cast_le.mpr he)
  push_cast at h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_pow] at h
  push_cast at h
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hc : (1:ℝ) ≤ C := by exact_mod_cast hC
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < (2:ℝ) by norm_num)) (Nat.cast_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_left (desc_base hC hd)
    (show 0 ≤ (C:ℝ)*(d:ℝ)^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ hc (n:=3)) (sq_nonneg (d:ℝ))
  have h₄ := mul_nonneg (show 0 ≤ (C:ℝ)^3*(d:ℝ)^2 by positivity) (log_nonneg hd')
  unfold allowance
  linarith only [h,h₁,h₂,h₃,h₄,show (d:ℝ) ≤ (d:ℝ)^2 by nlinarith,
    show 0 ≤ (d:ℝ) by positivity]


/-- With fixed discrete encoding budgets, the numerical conditions are
uniform in precision and independent of all advice values. -/
theorem finite_regime {n h v p : ℕ} (hC : 0 < C) (hn : cutoff (allowance C) ≤ n)
    (hnd : (n:ℝ)/4 ≤ d) (hdn : d ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hq : q = calls d ℓ (rate (allowance C)))
    (ht : 0 < labels) (he : labels ≤ Fintype.card (Pattern d q C ℓ))
    (hh : h ≤ C*(2*d*q+d)) (hB : 0 < B) (hb : B ≤ Fintype.card (Description d C))
    (hv : v ≤ C*d^2*(q+1)) (hp : p ≤ C) :
    0 < rate (allowance C) ∧ 8 ≤ rate (allowance C)*n ∧ 8192*(log d+1) ≤ ℓ ∧
    16*h ≤ d^2 ∧ log labels ≤ (d:ℝ)*ℓ/128 ∧
    log B + (v:ℝ)*log (3*(p:ℝ)) ≤ (d:ℝ)^2*ℓ/1024 := by
  have hA := allowance_one hC
  have hd : 0 < d := Nat.cast_pos (α:=ℝ) |>.mp (by
    linarith only [hnd,hn,cutoff_le hA,one_le_pow₀ hA (n:=2)])
  have hc : (C:ℝ) ≤ allowance C := by linarith only [allowance_ge hC,(Nat.cast_nonneg C : 0 ≤ (C:ℝ))]
  refine regime hA hn hnd hdn hl hq (path_log hd hC ht he) ?_ (description_log hd hC hB hb) ?_ ?_
  · exact le_trans (by exact_mod_cast hh : (h:ℝ) ≤ C*(2*(d:ℝ)*q+d))
      (mul_le_mul_of_nonneg_right hc (by positivity))
  · exact le_trans (by exact_mod_cast hv : (v:ℝ) ≤ C*(d:ℝ)^2*(q+1))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
  · rcases p.eq_zero_or_pos with hz | hz
    · simp only [hz,Nat.cast_zero,mul_zero,log_zero]
      exact zero_le_one.trans hA
    · linarith only [log_le_sub_one_of_pos (show 0 < 3*(p:ℝ) by positivity),
        show (p:ℝ) ≤ C by exact_mod_cast hp,allowance_ge hC]

end Feasibility.BlockWitness.Cube
