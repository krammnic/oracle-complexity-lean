import Feasibility.Intervals

/-! # Nested intervals with a variable contraction ratio -/
noncomputable section
namespace Feasibility.Near
open Disclosure.Simulation
open Intervals (σ abs_σ)

structure Scale where
  D : ℝ
  A : ℝ
  start : 0 < D
  ratio : 512 ≤ A

variable {S : ℕ} {k t : ℕ}

def radius (p : Scale) (t : ℕ) := p.D / p.A^t
theorem Apos (p : Scale) : 0 < p.A := lt_of_lt_of_le (by norm_num) p.ratio

def c (p : Scale) (θ : World 1 S) : ℕ → ℝ
  | 0 => 0
  | t+1 => c p θ t - 2 * radius p (t+1) * σ θ t

theorem pos (p : Scale) (t : ℕ) : 0 < radius p t := div_pos p.start (pow_pos (Apos p) _)

theorem step (p : Scale) (t : ℕ) : radius p t = p.A * radius p (t+1) := by
  have ha := Apos p
  rw [radius,radius,pow_succ]
  field_simp
  ring

theorem shrink (p : Scale) (t : ℕ) : 512 * radius p (t+1) ≤ radius p t := by
  rw [step p t]
  exact mul_le_mul_of_nonneg_right p.ratio (pos p (t+1)).le

theorem nested (p : Scale) (θ : World 1 S) (ht : k ≤ t) :
    |c p θ t - c p θ k| + radius p t ≤ radius p k := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
    rw [c,sub_right_comm,sub_eq_add_neg _ (2 * _ * _)]
    apply le_trans (add_le_add_right (abs_add_le _ _) _)
    rw [abs_neg,abs_mul,abs_σ,mul_one,abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) (pos p (t+1)))]
    linarith only [ih,pos p (t+1),shrink p t]

theorem size (p : Scale) (θ : World 1 S) (t : ℕ) : |c p θ t| ≤ p.D := by
  have hh := nested p θ (Nat.zero_le t)
  rw [c,sub_zero,show radius p 0 = p.D by simp [radius]] at hh
  linarith only [hh,pos p t]

theorem inside (p : Scale) (θ : World 1 S) (t : ℕ) (x : ℝ)
    (hx : |x - c p θ (t+1)| ≤ radius p (t+1)) :
    |x - c p θ t| ≤ radius p t / 2 := by
  have hh := abs_add_le (x-c p θ (t+1)) (c p θ (t+1)-c p θ t)
  rw [sub_add_sub_cancel, c,sub_right_comm (c p θ t),sub_self,zero_sub,
    abs_neg, abs_mul, abs_σ, mul_one,abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) (pos p (t+1)))] at hh
  rw [c] at hx
  linarith only [hh,hx,shrink p t,pos p (t+1)]

/-- A common prefix gives the same center, even for different hidden tails. -/
theorem center_eq (p : Scale) {θ η : World 1 S} (ht : ∀ j < t, σ θ j = σ η j) :
    c p θ t = c p η t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [c,c,ht t (by omega),ih (fun j hj => ht j (by omega))]

def amount (a : ℝ) (p : Scale) (θ : World 1 S) (t : ℕ) :=
  a * (2 * radius p (t+1) * σ θ t)

def series (b : ℝ → ℝ) (w : ℕ → ℝ) (a : ℝ) (p : Scale) (θ : World 1 S) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => series b w a p θ x t +
      amount a p θ t * w t * b ((x - c p θ t) / radius p t)

theorem series_eq (b : ℝ → ℝ) (w : ℕ → ℝ) (a : ℝ) (p : Scale) (x : ℝ) {θ η : World 1 S}
    (ht : ∀ j < t, σ θ j = σ η j) :
    series b w a p θ x t = series b w a p η x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : ∀ j < t, σ θ j = σ η j := fun j hj => ht j (by omega)
    rw [series,series,ih h,center_eq p h,amount,amount,ht t (by omega)]

theorem frozen {b : ℝ → ℝ} (hb : ∀ {x : ℝ}, 1 ≤ |x| → b x = 0)
    (w : ℕ → ℝ) (a : ℝ) (p : Scale) (θ : World 1 S) (x : ℝ) (hkt : k ≤ t)
    (hx : radius p k ≤ |x-c p θ k|) :
    series b w a p θ x t = series b w a p θ x k := by
  induction t, hkt using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    have hn := nested p θ h
    have hh := abs_add_le (x - c p θ t) (c p θ t - c p θ k)
    rw [sub_add_sub_cancel] at hh
    have he : 1 ≤ |(x-c p θ t)/radius p t| := by
      rw [abs_div,abs_of_pos (pos p t),le_div_iff₀ (pos p t)]
      linarith only [hx,hh,hn]
    rw [series,hb he,mul_zero,add_zero,ih]

theorem wrong_side (p : Scale) (θ : World 1 S) (k : ℕ) (x : ℝ)
    (he : 0 ≤ σ θ k * (x-c p θ k)) :
    2 * radius p (k+1) ≤ |x - c p θ (k+1)| := by
  have hh := le_abs_self (σ θ k * (x-c p θ (k+1)))
  rw [abs_mul, abs_σ, one_mul] at hh
  rw [c,sub_sub_eq_add_sub,add_sub_right_comm] at hh ⊢
  have hs : σ θ k ^ 2 = 1 := by rw [← sq_abs,abs_σ,one_pow]
  linarith only [hh,he,congrArg (fun z : ℝ => radius p (k+1) * z) hs]

theorem final_gap (p : Scale) (θ : World 1 S) (x : ℝ) (hk : k ≤ S)
    (hx : radius p k ≤ |x - c p θ k|) : radius p S ≤ |x - c p θ S| := by
  have h := abs_add_le (x - c p θ S) (c p θ S - c p θ k)
  rw [sub_add_sub_cancel] at h
  linarith only [nested p θ hk,h,hx]

end Feasibility.Near
