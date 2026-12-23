import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A compact perturbation for bounded condition numbers

Use a piecewise quadratic alternative to the cubic cutoff in Appendix A.
The derivative is continuous and piecewise linear, with knots at
±1/2, ±3/4, ±1. Truncated squares make the junction identities exact.
-/
noncomputable section
namespace Feasibility.Bump

def hinge (x : ℝ) : ℝ := max x 0 ^ 2

theorem hinge_deriv (x : ℝ) : HasDerivAt hinge (2 * max x 0) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε,hε,?_⟩
  intro t ht
  rw [dist_zero_right,Real.norm_eq_abs] at ht
  simp only [hinge,smul_eq_mul,Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_right ht.le (abs_nonneg t))
  rw [← sq,sq_abs,abs_le]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 (x+t) with hu|hu
  · rw [max_eq_left hx,max_eq_left hu]
    constructor <;> nlinarith
  · rw [max_eq_left hx,max_eq_right hu]
    constructor <;> nlinarith [sq_nonneg (x+t)]
  · rw [max_eq_right hx,max_eq_left hu]
    constructor <;> nlinarith [sq_nonneg (x+t)]
  · rw [max_eq_right hx,max_eq_right hu]
    constructor <;> nlinarith

def cut (x : ℝ) : ℝ :=
  7*hinge (x-1/2) - 12*hinge (x-3/4) + 5*hinge (x-1)

def slope (x : ℝ) : ℝ :=
  14*max (x-1/2) 0 - 24*max (x-3/4) 0 + 10*max (x-1) 0

def f (x : ℝ) : ℝ := x - cut x + cut (-x)
def g (x : ℝ) : ℝ := 1 - slope x - slope (-x)

theorem cut_deriv (x : ℝ) : HasDerivAt cut (slope x) x := by
  have hh (t : ℝ) := (hinge_deriv (x-t)).comp x ((hasDerivAt_id' x).sub_const t)
  convert (((hh (1/2)).const_mul 7).sub ((hh (3/4)).const_mul 12)).add
    ((hh 1).const_mul 5) using 1
  unfold slope
  ring

theorem deriv (x : ℝ) : HasDerivAt f (g x) x := by
  convert ((hasDerivAt_id' x).sub (cut_deriv x)).add
    ((cut_deriv (-x)).comp x (hasDerivAt_id' x).neg) using 1
  unfold g
  ring

theorem cut_zero {x : ℝ} (h : x ≤ 1/2) : cut x = 0 ∧ slope x = 0 := by
  have ha : x-1/2 ≤ 0 := by linarith
  have hb : x-3/4 ≤ 0 := by linarith
  have hc : x-1 ≤ 0 := by linarith
  simp [cut,slope,hinge,max_eq_right ha,max_eq_right hb,max_eq_right hc]
  simpa only [one_div] using h

theorem cut_linear {x : ℝ} (h : 1 ≤ x) : cut x = x ∧ slope x = 1 := by
  have ha : 0 ≤ x-1/2 := by linarith
  have hb : 0 ≤ x-3/4 := by linarith
  have hc : 0 ≤ x-1 := by linarith
  simp only [cut,slope,hinge,max_eq_left ha,max_eq_left hb,max_eq_left hc]
  constructor <;> ring

theorem core {x : ℝ} (h : |x| ≤ 1/2) : f x = x ∧ g x = 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨ha,hb⟩ := cut_zero hu
  obtain ⟨hc,hd⟩ := cut_zero (show -x ≤ 1/2 by linarith)
  simp [f,g,ha,hb,hc,hd]

theorem outside {x : ℝ} (h : 1 ≤ |x|) : f x = 0 ∧ g x = 0 := by
  rcases le_abs.mp h with hx|hx
  · obtain ⟨ha,hb⟩ := cut_linear hx
    obtain ⟨hc,hd⟩ := cut_zero (show -x ≤ 1/2 by linarith)
    simp [f,g,ha,hb,hc,hd]
  · obtain ⟨hc,hd⟩ := cut_linear (show 1 ≤ -x by linarith)
    obtain ⟨ha,hb⟩ := cut_zero (show x ≤ 1/2 by linarith)
    simp [f,g,ha,hb,hc,hd]

theorem slope_lip {x y : ℝ} (h : y ≤ x) : |slope x - slope y| ≤ 24 * (x-y) := by
  have hh (t : ℝ) :
      0 ≤ max (x-t) 0 - max (y-t) 0 ∧ max (x-t) 0 - max (y-t) 0 ≤ x-y := by
    refine ⟨sub_nonneg.mpr (max_le_max (by linarith) le_rfl),?_⟩
    have hu := (abs_sub_le_iff.mp (abs_max_sub_max_le_abs (x-t) (y-t) 0)).1
    rwa [sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr h)] at hu
  unfold slope
  rw [abs_le]
  constructor <;> linarith [hh (1/2),hh (3/4),hh 1]

theorem g_abs (x : ℝ) : g x = 1 - slope |x| := by
  rcases le_total 0 x with hx|hx
  · rw [g,abs_of_nonneg hx,(cut_zero (show -x ≤ 1/2 by linarith)).2,sub_zero]
  · rw [g,abs_of_nonpos hx,(cut_zero (show x ≤ 1/2 by linarith)).2,sub_zero]

theorem lip (x y : ℝ) : |g x - g y| ≤ 32 * |x-y| := by
  rw [g_abs,g_abs,sub_sub_sub_cancel_left]
  have hs : |slope (|y|) - slope (|x|)| ≤ 24 * |(|x|) - (|y|)| := by
    rcases le_total |x| |y| with hh|hh
    · rw [abs_sub_comm |x|,abs_of_nonneg (sub_nonneg.mpr hh)]
      exact slope_lip hh
    · rw [abs_sub_comm (slope |y|),abs_of_nonneg (sub_nonneg.mpr hh)]
      exact slope_lip hh
  linarith [abs_abs_sub_abs_le x y,abs_nonneg (x-y)]

end Feasibility.Bump
