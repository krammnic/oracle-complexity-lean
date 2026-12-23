import Feasibility.BlockCubeInputs

/-!
# One dimension-independent rate from fixed machine size estimates

The positive rate is chosen using a single complexity constant A.
Its choice is uniform in the state, dimension and precision. The large
threshold is explicit and is used only to simplify the inequalities.
-/
noncomputable section
namespace Feasibility.BlockWitness.Cube
open Real Survivors

variable {n d q h labels B v p : ℕ} {ℓ A : ℝ}

def rate (A : ℝ) := 1 / (131072*A^2)
def cutoff (A : ℝ) := 4*(8192*A^2)^2
def tableSize (d q : ℕ) (ℓ : ℝ) := blocks d ℓ*q+1
def alphabet (d q : ℕ) (ℓ : ℝ) := d + tableSize d q ℓ + q + 2

theorem rate_pos (hA : 1 ≤ A) : 0 < rate A := by
  unfold rate
  positivity

theorem rate_le (hA : 1 ≤ A) : rate A ≤ 1 := by
  have h := one_le_pow₀ hA (n := 2)
  unfold rate
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem rate_id (hA : 1 ≤ A) : 131072*A^2*rate A = 1 := by
  unfold rate
  field_simp

theorem cutoff_le (hA : 1 ≤ A) : 1048576*A^2 ≤ cutoff A := by
  have h := one_le_pow₀ hA (n := 2)
  unfold cutoff
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg A),sq_nonneg A]

theorem rate_size (hA : 1 ≤ A) (hn : cutoff A ≤ n) : 8 ≤ rate A*n := by
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [cutoff_le hA,hn]

theorem call_upper (hd : (d:ℝ) ≤ ℓ) (hA : 1 ≤ A) :
    (calls d ℓ (rate A):ℝ) ≤ rate A*d := by
  rw [calls,min_eq_left hd]
  exact Nat.floor_le (mul_nonneg (rate_pos hA).le (by positivity))

theorem call_dim (hd : (d:ℝ) ≤ ℓ) (hA : 1 ≤ A) : calls d ℓ (rate A) ≤ d := by
  exact_mod_cast (call_upper hd hA).trans
    (mul_le_of_le_one_left (by positivity) (rate_le hA))

/-- The factor of log d is absorbed by the precision at the stated threshold. -/
theorem high_log (hA : 1 ≤ A) (hd : 0 < d) (hdn : d ≤ n)
    (hn : cutoff A ≤ n) (hl : (n:ℝ) ≤ ℓ) :
    8192*A^2*(log d + 1) ≤ ℓ := by
  let C := 8192*A^2
  have hC : 0 < C := by unfold C; positivity
  have h := log_le_sub_one_of_pos (show 0 < (d:ℝ)/(2*C) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left h hC.le
  rw [mul_sub,mul_sub,show C*((d:ℝ)/(2*C)) = d/2 by field_simp; ring] at hm
  have hlog := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < 2*C by positivity)) hC.le
  change 4*C^2 ≤ (n:ℝ) at hn
  change C*(log d + 1) ≤ ℓ
  linarith only [hm,hlog,hC,hn,hl,(show (d:ℝ) ≤ n by exact_mod_cast hdn)]

/-- Even the cost of naming a pre-block repeat can use the whole
support bound Jq+1. -/
theorem alphabet_le (hd : 0 < d) (hl : (d:ℝ) ≤ ℓ) (hq : q ≤ d) :
    log (alphabet d q ℓ) ≤ 7*ℓ := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl' := hd'.trans hl
  have hq' : (q:ℝ) ≤ d := by exact_mod_cast hq
  have hj : (blocks d ℓ:ℝ) ≤ d*ℓ := by
    apply (Nat.floor_le (by positivity : 0 ≤ (d:ℝ)*ℓ/64)).trans
    linarith [show 0 ≤ (d:ℝ)*ℓ by positivity]
  have hb := mul_le_mul hj hq' (by positivity) (by positivity)
  have hd2 : (d:ℝ) ≤ (d:ℝ)^2*ℓ :=
    (show (d:ℝ) ≤ (d:ℝ)^2 by nlinarith only [hd']).trans (le_mul_of_one_le_right (sq_nonneg _) hl')
  have hbound : (alphabet d q ℓ:ℝ) ≤ 6*(d:ℝ)^2*ℓ := by
    unfold alphabet tableSize
    push_cast
    linarith only [hd',hq',hb,hd2]
  have h := log_le_log (show 0 < (alphabet d q ℓ:ℝ) by
    unfold alphabet; positivity) hbound
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow] at h
  norm_num at h
  linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),
    log_le_sub_one_of_pos (show 0 < (d:ℝ) by positivity),
    log_le_sub_one_of_pos (show 0 < ℓ by positivity),hl,hl']

theorem path_budget (hd : 0 < d) (hl : (d:ℝ) ≤ ℓ) (hA : 1 ≤ A)
    (hq : (q:ℝ) ≤ rate A*d)
    (ht : log labels ≤ A*(d*(q:ℝ)+q*log (alphabet d q ℓ))) :
    log labels ≤ (d:ℝ)*ℓ/128 := by
  have hq' : q ≤ d := by
    exact_mod_cast hq.trans (mul_le_of_le_one_left (by positivity) (rate_le hA))
  have hm : 0 ≤ ℓ := (Nat.cast_nonneg d).trans hl
  have hqlog := mul_le_mul_of_nonneg_left (alphabet_le hd hl hq') (Nat.cast_nonneg q)
  have hdq := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg q)
  have hi : 8*A*rate A ≤ 1/128 := by
    have h := mul_le_mul_of_nonneg_right (show A ≤ A^2 by nlinarith)
      (rate_pos hA).le
    linarith only [h,rate_id hA]
  calc
    _ ≤ A*(d*(q:ℝ)+q*log (alphabet d q ℓ)) := ht
    _ ≤ A*(8*(rate A*d)*ℓ) := mul_le_mul_of_nonneg_left
      (by linarith only [hqlog,hdq,mul_le_mul_of_nonneg_right hq hm]) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ (d:ℝ)*ℓ by positivity)]

theorem shared_budget (hn : cutoff A ≤ n) (hA : 1 ≤ A) (hnd : (n:ℝ)/4 ≤ d)
    (hq : (q:ℝ) ≤ rate A*d) (hh : (h:ℝ) ≤ A*(2*(d:ℝ)*q+d)) :
    16*h ≤ d^2 := by
  have hA' : A ≤ A^2 := by nlinarith
  have hd : 32*A ≤ d := by linarith only [hn,hnd,hA,hA',cutoff_le hA]
  have hq' : 64*A*rate A ≤ 1 := by
    linarith only [rate_id hA,mul_le_mul_of_nonneg_right hA' (rate_pos hA).le]
  have hs : 16*(h:ℝ) ≤ (d:ℝ)^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_left hq (show 0 ≤ A*d by positivity),
      mul_le_mul_of_nonneg_right hq' (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg d)]
  exact_mod_cast hs

theorem complexity_budget (hd : 0 < d) (hl : (d:ℝ) ≤ ℓ) (hA : 1 ≤ A)
    (hlog : 8192*A^2*(log d+1) ≤ ℓ)
    (hq : (q:ℝ) ≤ rate A*d)
    (hB : log B ≤ A*(d:ℝ)^2*(log d+1))
    (hv : (v:ℝ) ≤ A*(d:ℝ)^2*(q+1)) (hp : log (3*(p:ℝ)) ≤ A) :
    log B + (v:ℝ)*log (3*(p:ℝ)) ≤ (d:ℝ)^2*ℓ/1024 := by
  have hA' : A ≤ A^2 := by nlinarith
  have hld := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have h₁ := mul_le_mul_of_nonneg_right hA'
    (show 0 ≤ (d:ℝ)^2*(log d+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hlog (sq_nonneg (d:ℝ))
  have h₃ := mul_le_mul_of_nonneg_right hld (show 0 ≤ A^2*(d:ℝ)^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hq (show 0 ≤ A^2*(d:ℝ)^2 by positivity)
  have h₅ := congrArg (fun x : ℝ => x*(d:ℝ)^3) (rate_id hA)
  dsimp only at h₅
  have h₆ := mul_le_mul_of_nonneg_right hl (sq_nonneg (d:ℝ))
  linarith only [hB,h₁,h₂,h₃,h₄,h₅,h₆,
    mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ A),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg v),pow_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)) 3]


/-- Numerical fields needed by Facts under the standard description
size estimates. No parameter depends on an individual machine state. -/
theorem regime (hA : 1 ≤ A) (hn : cutoff A ≤ n)
    (hnd : (n:ℝ)/4 ≤ d) (hdn : d ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hq : q = calls d ℓ (rate A))
    (ht : log labels ≤ A*(d*(q:ℝ)+q*log (alphabet d q ℓ)))
    (hh : (h:ℝ) ≤ A*(2*(d:ℝ)*q+d))
    (hB : log B ≤ A*(d:ℝ)^2*(log d+1))
    (hv : (v:ℝ) ≤ A*(d:ℝ)^2*(q+1)) (hp : log (3*(p:ℝ)) ≤ A) :
    0 < rate A ∧ 8 ≤ rate A*n ∧ 8192*(log d+1) ≤ ℓ ∧ 16*h ≤ d^2 ∧
    log labels ≤ (d:ℝ)*ℓ/128 ∧
    log B + (v:ℝ)*log (3*(p:ℝ)) ≤ (d:ℝ)^2*ℓ/1024 := by
  have hd : 0 < d := Nat.cast_pos (α:=ℝ) |>.mp (by
    linarith only [hnd,hn,cutoff_le hA,one_le_pow₀ hA (n:=2)])
  have hdl : (d:ℝ) ≤ ℓ := (show (d:ℝ) ≤ n by exact_mod_cast hdn).trans hl
  have hq' : (q:ℝ) ≤ rate A*d := hq.symm ▸ call_upper hdl hA
  have hlog := high_log hA hd hdn hn hl
  have ht' : 8192*(log d+1) ≤ ℓ := by
    have hc := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
    linarith only [hlog, mul_le_mul_of_nonneg_right (one_le_pow₀ hA (n:=2))
      (show 0 ≤ log d+1 by positivity)]
  exact ⟨rate_pos hA, rate_size hA hn, ht', shared_budget hn hA hnd hq' hh,
    path_budget hd hdl hA hq' ht, complexity_budget hd hdl hA hlog hq' hB hv hp⟩

end Feasibility.BlockWitness.Cube
