import Feasibility.Intervals
import Feasibility.SimulationBump

/-! Compactly supported perturbations do not accumulate Lipschitz losses.
The old derivative is constant wherever the next derivative may vary. -/
noncomputable section
namespace Feasibility.Intervals
open Disclosure.Simulation

variable {S : ℕ} {D μ : ℝ} {k t : ℕ}

theorem glue {a b L : ℝ} {u v : ℝ → ℝ}
    (hu : ∀ x y, |u x - u y| ≤ L * |x-y|)
    (hv : ∀ x y, |v x - v y| ≤ L * |x-y|)
    (flat : ∀ x y, |x-a| ≤ b → |y-a| ≤ b → u x = u y)
    (away : ∀ x, b ≤ |x-a| → v x = 0)
    (x y : ℝ) : |(u x + v x) - (u y + v y)| ≤ L * |x-y| := by
  have one (x y : ℝ) (hx : |x-a| ≤ b) (hy : b ≤ |y-a|) :
      |(u x + v x) - (u y + v y)| ≤ L * |x-y| := by
    obtain ⟨z,hz,he⟩ : ∃ z, |z-a| = b ∧ |x-z| + |z-y| = |x-y| := by
      obtain ⟨hl,hr⟩ := abs_le.mp hx
      rcases le_abs.mp hy with h|h
      · refine ⟨a+b, ?_, ?_⟩
        · rw [add_sub_cancel_left, abs_of_nonneg ((abs_nonneg _).trans hx)]
        · rw [abs_of_nonpos (by linarith : x-(a+b) ≤ 0),
              abs_of_nonpos (by linarith : a+b-y ≤ 0), abs_of_nonpos (by linarith : x-y ≤ 0)]
          ring
      · refine ⟨a-b, ?_, ?_⟩
        · rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg ((abs_nonneg _).trans hx)]
        · rw [abs_of_nonneg (by linarith : 0 ≤ x-(a-b)),
              abs_of_nonneg (by linarith : 0 ≤ a-b-y), abs_of_nonneg (by linarith : 0 ≤ x-y)]
          ring
    refine le_trans (abs_sub_le _ (u z + v z) _) ?_
    have h := hv x z
    rw [away z hz.ge] at h
    rw [flat x z hx hz.le,add_sub_add_left_eq_sub,away z hz.ge,away y hy,add_zero,add_zero, ← he,
      mul_add]
    exact add_le_add h (hu z y)
  rcases le_total |x-a| b with hx|hx <;> rcases le_total |y-a| b with hy|hy
  · rw [flat x y hx hy,add_sub_add_left_eq_sub]
    exact hv x y
  · exact one x y hx hy
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact one y x hy hx
  · rw [away x hx,away y hy,add_zero,add_zero]
    exact hu x y

def F (μ D : ℝ) (θ : World 1 S) (t : ℕ) (x : ℝ) :=
  series Bump.f (radius D) μ D θ x t

def G (μ D : ℝ) (θ : World 1 S) (t : ℕ) (x : ℝ) :=
  series Bump.g (fun _ => 1) μ D θ x t

theorem derivative (μ : ℝ) (hD : 0 < D) (θ : World 1 S) (t : ℕ) (x : ℝ) :
    HasDerivAt (F μ D θ t) (G μ D θ t x) x := by
  induction t with
  | zero => exact hasDerivAt_const _ _
  | succ t ih =>
    have hd := ((hasDerivAt_id' x).sub_const (c D θ t)).div_const (radius D t)
    have hh := ih.add (((Bump.deriv _).comp x hd).const_mul
      (amount μ D θ t * radius D t))
    unfold G
    rw [series,mul_one]
    have he (v : ℝ) : amount μ D θ t * v = amount μ D θ t * radius D t *
        (v * (1/radius D t)) := by
      have := pos hD t
      field_simp
      ring
    rw [he]
    exact hh

theorem flat (μ : ℝ) (hD : 0 < D) (θ : World 1 S) (t : ℕ)
    (x : ℝ) (hx : |x-c D θ t| ≤ radius D t) :
    G μ D θ t x = -(3*μ/2) * c D θ t := by
  induction t with
  | zero => simp [G,series,c]
  | succ t ih =>
    have hi := inside hD θ t x hx
    have hc := (Bump.core (show |(x-c D θ t) / radius D t| ≤ 1/2 by
      rw [abs_div,abs_of_pos (pos hD t),div_le_iff₀ (pos hD t)]
      linarith only [hi])).2
    have he := ih (by linarith only [hi,pos hD t])
    unfold G at he ⊢
    rw [series,hc,he,c,amount]
    ring

theorem lip (hm : 0 < μ) (hD : 0 < D) (θ : World 1 S) (t : ℕ)
    (x y : ℝ) : |G μ D θ t x - G μ D θ t y| ≤ μ/2 * |x-y| := by
  induction t generalizing x y with
  | zero => simp only [G,series,sub_zero,abs_zero]; positivity
  | succ t ih =>
    let v := fun x => amount μ D θ t * 1 * Bump.g ((x - c D θ t)/radius D t)
    have h := pos hD t
    have hh := pos hD (t+1)
    have hv (u z : ℝ) : |v u - v z| ≤ μ/2 * |u-z| := by
      unfold v
      rw [← mul_sub, abs_mul, mul_one]
      apply le_trans (mul_le_mul_of_nonneg_left (Bump.lip _ _) (abs_nonneg _))
      rw [div_sub_div_same,sub_sub_sub_cancel_right,abs_div,abs_of_pos h,amount,abs_mul,
        abs_of_pos (by positivity : 0 < 3*μ/2),abs_mul,abs_σ,mul_one,
        abs_of_pos (by positivity : 0 < 2 * radius D (t+1))]
      rw [step D t]
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [show 0 ≤ μ * radius D (t+1) * |u-z| by positivity]
    have ha (u : ℝ) (hu : radius D t ≤ |u-c D θ t|) : v u = 0 := by
      have hb := (Bump.outside (show 1 ≤ |(u-c D θ t)/radius D t| by
        rwa [abs_div,abs_of_pos h,le_div_iff₀ h,one_mul])).2
      unfold v
      rw [hb,mul_zero]
    exact glue ih hv (fun u z hu hz => (flat μ hD θ t u hu).trans (flat μ hD θ t z hz).symm)
      ha x y

end Feasibility.Intervals
