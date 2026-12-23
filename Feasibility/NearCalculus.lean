import Feasibility.NearIntervals
import Feasibility.IntervalCalculus

/-! # Scaled derivatives on the nested intervals -/
noncomputable section
namespace Feasibility.Near
open Disclosure.Simulation
open Intervals (σ abs_σ glue)
variable {S : ℕ} {a B : ℝ}

def F (a : ℝ) (p : Scale) (θ : World 1 S) (t : ℕ) (x : ℝ) :=
  series Bump.f (radius p) a p θ x t

def G (a : ℝ) (p : Scale) (θ : World 1 S) (t : ℕ) (x : ℝ) :=
  series Bump.g (fun _ => 1) a p θ x t

theorem derivative (a : ℝ) (p : Scale) (θ : World 1 S) (t : ℕ) (x : ℝ) :
    HasDerivAt (F a p θ t) (G a p θ t x) x := by
  induction t with
  | zero => exact hasDerivAt_const _ _
  | succ t ih =>
    have hd := ((hasDerivAt_id' x).sub_const (c p θ t)).div_const (radius p t)
    have hh := ih.add (((Bump.deriv _).comp x hd).const_mul
      (amount a p θ t * radius p t))
    unfold G
    rw [series,mul_one]
    have he (v : ℝ) : amount a p θ t * v = amount a p θ t * radius p t *
        (v * (1/radius p t)) := by
      have := pos p t
      field_simp
      ring
    rw [he]
    exact hh

theorem flat (a : ℝ) (p : Scale) (θ : World 1 S) (t : ℕ)
    (x : ℝ) (hx : |x-c p θ t| ≤ radius p t) :
    G a p θ t x = -a * c p θ t := by
  induction t with
  | zero => simp [G,series,c]
  | succ t ih =>
    have hi := inside p θ t x hx
    have hc := (Bump.core (show |(x-c p θ t) / radius p t| ≤ 1/2 by
      rw [abs_div,abs_of_pos (pos p t),div_le_iff₀ (pos p t)]
      linarith only [hi])).2
    have he := ih (by linarith only [hi,pos p t])
    unfold G at he ⊢
    rw [series,hc,he,c,amount]
    ring

theorem lip (ha : 0 < a) (hb : 0 < B) (p : Scale) (hc : 64*a ≤ B*p.A) (θ : World 1 S) (t : ℕ)
    (x y : ℝ) : |G a p θ t x - G a p θ t y| ≤ B * |x-y| := by
  induction t generalizing x y with
  | zero => simp only [G,series,sub_zero,abs_zero]; positivity
  | succ t ih =>
    let v := fun x => amount a p θ t * 1 * Bump.g ((x - c p θ t)/radius p t)
    have h := pos p t
    have hh := pos p (t+1)
    have hv (u z : ℝ) : |v u - v z| ≤ B * |u-z| := by
      unfold v
      rw [← mul_sub, abs_mul, mul_one]
      apply le_trans (mul_le_mul_of_nonneg_left (Bump.lip _ _) (abs_nonneg _))
      rw [div_sub_div_same,sub_sub_sub_cancel_right,abs_div,abs_of_pos h,amount,abs_mul,
        abs_of_pos (by positivity : 0 < a),abs_mul,abs_σ,mul_one,
        abs_of_pos (by positivity : 0 < 2 * radius p (t+1))]
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ h,step p t]
      linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ radius p (t+1) * |u-z| by positivity)]
    have out (u : ℝ) (hu : radius p t ≤ |u-c p θ t|) : v u = 0 := by
      have hb := (Bump.outside (show 1 ≤ |(u-c p θ t)/radius p t| by
        rwa [abs_div,abs_of_pos h,le_div_iff₀ h,one_mul])).2
      unfold v
      rw [hb,mul_zero]
    exact glue ih hv (fun u z hu hz => (flat a p θ t u hu).trans (flat a p θ t z hz).symm)
      out x y

end Feasibility.Near
