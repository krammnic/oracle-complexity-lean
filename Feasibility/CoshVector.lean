import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A dimension-free one-step bound for the hyperbolic cosine potential

Apply two scalar derivative comparisons on the radial displacement.
The unused part of the quadratic remainder pays for the difference
between radial displacement and the linear functional in the noise.
No derivative of the norm at zero is needed.
-/
noncomputable section
namespace Feasibility.Batch
open Real
open scoped RealInnerProductSpace

private theorem upper {f g f' g' : ℝ → ℝ} {b : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h0 : f 0 ≤ g 0) (hd : ∀ t, 0 ≤ t → t ≤ b → f' t ≤ g' t)
    (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ b) : f x ≤ g x :=
  image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := b) (f' := f') (B' := g')
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).hasDerivWithinAt) h0
    (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => hd t ht.1 ht.2.le) ⟨hx,hb⟩

private theorem dcosh (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have he := ((Real.hasDerivAt_exp x).add (hasDerivAt_id' x).neg.exp).div_const 2
  rw [show Real.cosh = fun t => (Real.exp t + Real.exp (-t))/2 by
    funext t; exact Real.cosh_eq t,Real.sinh_eq,sub_eq_add_neg]
  simpa only [mul_neg_one] using he

private theorem dsinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have he := ((Real.hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp).div_const 2
  rw [show Real.sinh = fun t => (Real.exp t - Real.exp (-t))/2 by
    funext t; exact Real.sinh_eq t,Real.cosh_eq]
  simpa only [mul_neg_one,sub_neg_eq_add] using he

theorem radial_slope {r : ℝ} (hr : 0 ≤ r) : sinh r ≤ r * cosh r := by
  apply upper (b := r) (g := fun t => t * cosh t) (g' := fun t => 1 * cosh t + t * sinh t)
    dsinh (fun t => (hasDerivAt_id' t).mul (dcosh t)) (by simp) _ r hr le_rfl
  intro t ht _
  have hn : 0 ≤ sinh t := by
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
  change cosh t ≤ 1*cosh t + t*sinh t
  rw [one_mul]
  exact le_add_of_nonneg_right (mul_nonneg ht hn)

private theorem translation (r : ℝ) {d h : ℝ} (hd : |d| ≤ h) :
    cosh (r+d) ≤ cosh r * exp h := by
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  rw [cosh_eq,cosh_eq,neg_add,exp_add,exp_add]
  linarith only [
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) (exp_pos r).le,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -d ≤ h by linarith)) (exp_pos (-r)).le]

theorem radial_taylor (r : ℝ) {d h : ℝ} (hd : |d| ≤ h) :
    cosh (r+d) ≤ cosh r + sinh r * d + cosh r * (d^2/2 * exp h) := by
  let v (t : ℝ) := r+t*d
  let M := cosh r * exp h * d^2
  have hv (t : ℝ) : HasDerivAt v d t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const d).const_add r
  have h1 (t : ℝ) : HasDerivAt (fun x => sinh (v x) * d) (cosh (v t) * d * d) t :=
    ((dsinh _).comp t (hv t)).mul_const d
  have h2 (t : ℝ) : HasDerivAt (fun x => sinh r * d + x*M) M t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const M).const_add (sinh r*d)
  have he (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : cosh (v t) * d * d ≤ M := by
    have hh : |t*d| ≤ h := by
      rw [abs_mul,abs_of_nonneg ht]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hd
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (translation r hh) (sq_nonneg d)
  have hb (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
      sinh (v t) * d ≤ sinh r * d + t*M :=
    upper h1 h2 (by simp [v]) he t ht hu
  have hf (t : ℝ) : HasDerivAt (fun x => cosh (v x)) (sinh (v t) * d) t :=
    (dcosh _).comp t (hv t)
  have hg (t : ℝ) :
      HasDerivAt (fun x => cosh r + x*(sinh r*d) + x^2*(M/2)) (sinh r*d + t*M) t := by
    convert (((hasDerivAt_id' t).mul_const (sinh r*d)).const_add (cosh r)).add
      (((hasDerivAt_id' t).pow 2).mul_const (M/2)) using 1
    ring
  have ht := upper hf hg (by simp [v]) hb 1 zero_le_one le_rfl
  simp only [v,M,one_mul,one_pow] at ht
  linarith only [ht]


theorem radial_correction {r d h t : ℝ} (hr : 0 < r) (hd : |d| ≤ h)
    (ht : 2*r*(d-t) = h^2-d^2) :
    cosh (r+d) ≤ cosh r + sinh r * t + cosh r * (h^2/2 * exp h) := by
  have hh : 0 ≤ h := (abs_nonneg d).trans hd
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hs
  have ht' : 0 ≤ d-t :=
    nonneg_of_mul_nonneg_right (by rw [ht]; exact sub_nonneg.mpr hs)
      (by positivity : 0 < 2*r)
  have he : 1 ≤ exp h := by linarith only [add_one_le_exp h,hh]
  have hc : sinh r ≤ r * cosh r * exp h :=
    (radial_slope hr.le).trans (le_mul_of_one_le_right
      (mul_nonneg hr.le (cosh_pos r).le) he)
  have hq := mul_le_mul_of_nonneg_right hc ht'
  have heq := congrArg (fun x : ℝ => x * cosh r * exp h) ht
  dsimp only at heq
  linarith only [radial_taylor r hd,hq,heq]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Pointwise exponential-potential bound, including the origin. -/
theorem vector (u z : X) {a : ℝ} (ha : 0 < a) :
    Real.cosh (a*‖u+z‖) ≤ Real.cosh (a*‖u‖) + (a*Real.sinh (a*‖u‖)/‖u‖)*⟪u,z⟫ +
      Real.cosh (a*‖u‖)*(a^2/2*‖z‖^2 * Real.exp (a*‖z‖)) := by
  by_cases hu : u = 0
  · subst u
    have hh := radial_taylor 0 (abs_le.mpr
      (show -(a*‖z‖) ≤ a*‖z‖ ∧ a*‖z‖ ≤ a*‖z‖ from
        ⟨neg_le_self (by positivity),le_rfl⟩))
    simp only [zero_add,cosh_zero,sinh_zero,zero_mul,add_zero,mul_pow,one_mul] at hh
    simp only [zero_add,norm_zero,mul_zero,cosh_zero,sinh_zero,zero_div,zero_mul,add_zero,one_mul]
    linarith only [hh]
  have hp := norm_pos_iff.mpr hu
  let d := a*‖u+z‖-a*‖u‖
  let t := a*⟪u,z⟫/‖u‖
  have hd : |d| ≤ a*‖z‖ := by
    unfold d
    rw [← mul_sub,abs_mul,abs_of_pos ha]
    have hb := abs_norm_sub_norm_le (u+z) u
    rw [add_sub_cancel_left] at hb
    exact mul_le_mul_of_nonneg_left hb ha.le
  have ht : 2*(a*‖u‖)*(d-t) = (a*‖z‖)^2-d^2 := by
    unfold d t
    rw [mul_sub (2*(a*‖u‖)),
      show 2*(a*‖u‖)*(a*⟪u,z⟫/‖u‖) = 2*a^2*⟪u,z⟫ by field_simp; ring]
    have he := congrArg (fun x : ℝ => a^2*x) (norm_add_sq_real u z)
    dsimp only at he
    linarith only [he]
  have h := radial_correction (mul_pos ha hp) hd ht
  rw [show a*‖u‖ + d = a*‖u+z‖ from add_sub_cancel _ _] at h
  unfold t at h
  convert h using 1
  ring

end Feasibility.Batch
