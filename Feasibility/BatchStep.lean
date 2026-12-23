import Feasibility.CoshVector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-! # The exponential moment of one centered Hilbert-space increment -/
noncomputable section
namespace Feasibility.Batch
open Real MeasureTheory
open scoped RealInnerProductSpace
variable {a σ v : ℝ}

theorem absorb (hv : 0 ≤ v) : 1 + v * exp (v/2) ≤ exp v := by
  have hh := mul_le_mul_of_nonneg_right (Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ v/2)) (exp_pos (v/2)).le
  rw [sinh_eq,div_mul_eq_mul_div,div_mul_eq_mul_div,sub_mul,← exp_add,← exp_add,neg_add_cancel,exp_zero,
    add_halves] at hh
  linarith only [hh]

theorem scalar (ha : 0 < a) (hs : 0 < σ) (t : ℝ) :
    a^2/2*t^2 * exp (a*t) ≤
      ((a^2*σ^2)*exp ((a^2*σ^2)/2) / exp 1) * exp (t^2/σ^2) := by
  let r := t^2/σ^2
  let w := a^2*σ^2
  have h1 : a*t ≤ (w+r)/2 := by
    unfold w r
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (a*σ^2-t)]
  have h2 : r/2 ≤ exp (r/2-1) := by linarith only [add_one_le_exp (r/2-1)]
  have hw : 0 ≤ w := by unfold w; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hid : a^2/2*t^2 = w*(r/2) := by unfold w r; field_simp; ring
  rw [hid]
  calc
    _ ≤ w * exp (r/2-1) * exp ((w+r)/2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 hw) (exp_le_exp.mpr h1)
        (exp_pos _).le (by positivity)
    _ = _ := by
      change w * exp (r/2-1) * exp ((w+r)/2) = w * exp (w/2) / exp 1 * exp r
      rw [mul_assoc, ← exp_add, mul_div_assoc, mul_assoc w _ (exp r), ← exp_sub, ← exp_add]
      congr 2
      ring

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν]

/-- Hypotheses on the law of an individual noise vector. The last two
fields express a finite exponential-square moment bounded by Euler's number. -/
structure Noise (ν : Measure X) (σ : ℝ) : Prop where
  integrable : Integrable (fun z : X => z) ν
  centered : (∫ z, z ∂ν) = 0
  finite : Integrable (fun z => exp (‖z‖^2/σ^2)) ν
  bound : (∫ z, exp (‖z‖^2/σ^2) ∂ν) ≤ exp 1

theorem one_step (ha : 0 < a) (hs : 0 < σ) (h : Noise ν σ) (u : X) :
    Integrable (fun z => cosh (a*‖u+z‖)) ν ∧
    (∫ z, cosh (a*‖u+z‖) ∂ν) ≤ cosh (a*‖u‖) * exp (a^2*σ^2) := by
  let c := cosh (a*‖u‖)
  let d := a*sinh (a*‖u‖)/‖u‖
  let w := a^2*σ^2
  let B := c * (w * exp (w/2) / exp 1)
  have hc : 0 < c := cosh_pos _
  have hw : 0 ≤ w := by unfold w; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have h0 : Integrable (fun _ : X => c) ν := integrable_const c
  have h1 : Integrable (fun z => ⟪u,z⟫) ν := h.integrable.const_inner u
  have h2 := h1.const_mul d
  have h3 := h.finite.const_mul B
  have hi := (h0.add h2).add h3
  have hm (z : X) : cosh (a*‖u+z‖) ≤ c + d*⟪u,z⟫ + B*exp (‖z‖^2/σ^2) := by
    refine (vector u z ha).trans (add_le_add_left ?_ _)
    unfold B
    rw [mul_assoc c]
    exact mul_le_mul_of_nonneg_left (scalar ha hs ‖z‖) hc.le
  have hf : Integrable (fun z => cosh (a*‖u+z‖)) ν := by
    apply hi.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_pos (cosh_pos _)]
      exact hm z
  refine ⟨hf, (integral_mono hf hi hm).trans ?_⟩
  have hm0 : (∫ z, ⟪u,z⟫ ∂ν) = 0 := by
    have hh := integral_inner (𝕜 := ℝ) h.integrable u
    rw [h.centered,inner_zero_right] at hh
    exact hh
  rw [integral_add' (h0.add h2) h3,integral_add' h0 h2]
  simp only [
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,hm0,mul_zero,add_zero]
  have hid : c + B*exp 1 = c*(1+w*exp (w/2)) := by
    unfold B
    rw [mul_assoc c,div_mul_cancel₀ _ (exp_pos _).ne']
    ring
  exact (add_le_add_left (mul_le_mul_of_nonneg_left h.bound hB) c).trans
    (hid.le.trans (mul_le_mul_of_nonneg_left (absorb hw) hc.le))

end Feasibility.Batch
