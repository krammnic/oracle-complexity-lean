import Feasibility.SimulationProfile

/-!
Nested one-dimensional intervals for the remaining bounded condition numbers.
The sign at level t moves the center by two child radii. All later
perturbations are supported strictly on that side of the parent center.
-/
noncomputable section
namespace Feasibility.Intervals
open Disclosure.Simulation

variable {S : ℕ} {D μ : ℝ} {k t : ℕ}
def radius (D : ℝ) (t : ℕ) := D / 512^t
def σ (θ : World 1 S) (t : ℕ) : ℝ :=
  if ht : t < S then if (θ (0,⟨t,ht⟩)).1 then 1 else -1 else 1

@[simp] theorem abs_σ (θ : World 1 S) (t : ℕ) : |σ θ t| = 1 := by
  unfold σ
  split
  · split <;> norm_num
  · norm_num

def c (D : ℝ) (θ : World 1 S) : ℕ → ℝ
  | 0 => 0
  | t+1 => c D θ t - 2 * radius D (t+1) * σ θ t

theorem pos (hD : 0 < D) (t : ℕ) : 0 < radius D t := by unfold radius; positivity

theorem step (D : ℝ) (t : ℕ) : radius D t = 512 * radius D (t+1) := by
  rw [radius,radius,pow_succ]
  ring

theorem nested (hD : 0 < D) (θ : World 1 S) (ht : k ≤ t) :
    |c D θ t - c D θ k| + radius D t ≤ radius D k := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
    rw [step D t] at ih
    rw [c,sub_right_comm,sub_eq_add_neg _ (2 * _ * _)]
    apply le_trans (add_le_add_right (abs_add_le _ _) _)
    rw [abs_neg,abs_mul,abs_σ,mul_one,abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) (pos hD (t+1)))]
    linarith only [ih,pos hD (t+1)]

theorem size (hD : 0 < D) (θ : World 1 S) (t : ℕ) : |c D θ t| ≤ D := by
  have hh := nested hD θ (Nat.zero_le t)
  rw [c,sub_zero,show radius D 0 = D by simp [radius]] at hh
  linarith only [hh,pos hD t]

theorem inside (hD : 0 < D) (θ : World 1 S) (t : ℕ) (x : ℝ)
    (hx : |x - c D θ (t+1)| ≤ radius D (t+1)) :
    |x - c D θ t| ≤ radius D t / 2 := by
  have hh := abs_add_le (x-c D θ (t+1)) (c D θ (t+1)-c D θ t)
  rw [sub_add_sub_cancel, c,sub_right_comm (c D θ t),sub_self,zero_sub,
    abs_neg, abs_mul, abs_σ, mul_one,abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) (pos hD (t+1)))] at hh
  rw [c] at hx
  linarith only [hh,hx,step D t,pos hD (t+1)]

/-- A common prefix gives the same center, even for different hidden tails. -/
theorem center_eq (D : ℝ) {θ η : World 1 S} (ht : ∀ j < t, σ θ j = σ η j) :
    c D θ t = c D η t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [c,c,ht t (by omega),ih (fun j hj => ht j (by omega))]

def amount (μ D : ℝ) (θ : World 1 S) (t : ℕ) :=
  (3*μ/2) * (2 * radius D (t+1) * σ θ t)

def series (b : ℝ → ℝ) (w : ℕ → ℝ) (μ D : ℝ) (θ : World 1 S) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => series b w μ D θ x t +
      amount μ D θ t * w t * b ((x - c D θ t) / radius D t)

theorem series_eq (b : ℝ → ℝ) (w : ℕ → ℝ) (μ D x : ℝ) {θ η : World 1 S}
    (ht : ∀ j < t, σ θ j = σ η j) :
    series b w μ D θ x t = series b w μ D η x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : ∀ j < t, σ θ j = σ η j := fun j hj => ht j (by omega)
    rw [series,series,ih h,center_eq D h,amount,amount,ht t (by omega)]

theorem frozen {b : ℝ → ℝ} (hb : ∀ {x : ℝ}, 1 ≤ |x| → b x = 0)
    (w : ℕ → ℝ) (μ : ℝ) (hD : 0 < D) (θ : World 1 S) (x : ℝ) (hkt : k ≤ t)
    (hx : radius D k ≤ |x-c D θ k|) :
    series b w μ D θ x t = series b w μ D θ x k := by
  induction t, hkt using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    have hn := nested hD θ h
    have hh := abs_add_le (x - c D θ t) (c D θ t - c D θ k)
    rw [sub_add_sub_cancel] at hh
    have he : 1 ≤ |(x-c D θ t)/radius D t| := by
      rw [abs_div,abs_of_pos (pos hD t),le_div_iff₀ (pos hD t)]
      linarith only [hx,hh,hn]
    rw [series,hb he,mul_zero,add_zero,ih]

theorem wrong_side (D : ℝ) (θ : World 1 S) (k : ℕ) (x : ℝ)
    (he : 0 ≤ σ θ k * (x-c D θ k)) :
    2 * radius D (k+1) ≤ |x - c D θ (k+1)| := by
  have hh := le_abs_self (σ θ k * (x-c D θ (k+1)))
  rw [abs_mul, abs_σ, one_mul] at hh
  rw [c,sub_sub_eq_add_sub,add_sub_right_comm] at hh ⊢
  have hs : σ θ k ^ 2 = 1 := by rw [← sq_abs,abs_σ,one_pow]
  linarith only [hh,he,congrArg (fun z : ℝ => radius D (k+1) * z) hs]

theorem final_gap (hD : 0 < D) (θ : World 1 S) (x : ℝ) (hk : k ≤ S)
    (hx : radius D k ≤ |x - c D θ k|) : radius D S ≤ |x - c D θ S| := by
  have h := abs_add_le (x - c D θ S) (c D θ S - c D θ k)
  rw [sub_add_sub_cancel] at h
  linarith only [nested hD θ hk,h,hx]

end Feasibility.Intervals
