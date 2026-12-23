import Feasibility.GridRoots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Critical equations for a polynomial penalty on a box -/
noncomputable section
namespace Feasibility.Grid
open Set Filter Topology
variable {I J : Type} [Fintype I] [Fintype J] {D : ℕ} {f : (I → ℝ) → ℝ}

theorem Poly.smooth (h : Poly D f) : ContDiff ℝ 1 f := by
  induction h with
  | const => exact contDiff_const
  | var i => exact contDiff_apply ℝ ℝ i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | up _ _ ih => exact ih

def vary [DecidableEq I] (x : I → ℝ) (i : I) (s : ℝ) (j : I) :=
  x j + if j = i then s else 0

omit [Fintype I] in
@[simp] theorem vary_zero [DecidableEq I] (x : I → ℝ) (i : I) : vary x i 0 = x := by
  ext; simp [vary]

omit [Fintype I] in
theorem vary_deriv [DecidableEq I] (x : I → ℝ) (i j : I) :
    HasDerivAt (fun s => vary x i s j) (if j = i then (1:ℝ) else 0) 0 := by
  by_cases h : j = i
  · simpa only [vary, if_pos h] using (hasDerivAt_id' (0:ℝ)).const_add (x j)
  · simpa [vary,h] using hasDerivAt_const (0:ℝ) (x j)

omit [Fintype I] in
theorem Poly.slope [DecidableEq I] (h : Poly D f) (i : I) :
    ∃ g, Poly D g ∧ ∀ x, HasDerivAt (fun s => f (vary x i s)) (g x) 0 := by
  induction h with
  | const c => exact ⟨_, Poly.const 0, fun _ => hasDerivAt_const _ c⟩
  | var j => exact ⟨_, (Poly.const _).up (Nat.zero_le _), fun x => vary_deriv x i j⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha,da⟩ := ih
    obtain ⟨b,hb,db⟩ := jh
    exact ⟨_,ha.add hb,fun x => (da x).add (db x)⟩
  | mul hf hg ih jh =>
    obtain ⟨a,ha,da⟩ := ih
    obtain ⟨b,hb,db⟩ := jh
    exact ⟨_,(ha.mul hg).add (hf.mul hb), fun x => by
      simpa only [vary_zero] using (da x).mul (db x)⟩
  | up _ h ih =>
    obtain ⟨a,ha,da⟩ := ih
    exact ⟨_,ha.up h,da⟩

def loss (F : (I → ℝ) → J → ℝ) (y : J → ℝ) (x : I → ℝ) :=
  ∑ j, (F x j - y j)^2

variable {F : (I → ℝ) → J → ℝ} {y : J → ℝ}

omit [Fintype I] in
theorem loss_poly (h : ∀ j, Poly D (fun x => F x j)) (y : J → ℝ) :
    Poly (2*D) (loss F y) := by
  unfold loss
  apply Poly.sum
  intro j _
  have h' := (h j).sub ((Poly.const (y j)).up (Nat.zero_le _))
  simpa only [two_mul,sq] using h'.mul h'

omit [Fintype I] in
theorem loss_zero {x : I → ℝ} (h : F x = y) : loss F y x = 0 := by simp [loss,h]

omit [Fintype I] in
theorem loss_pos {x : I → ℝ} (h : F x ≠ y) : 0 < loss F y x := by
  have h' : ¬ ∀ j, F x j = y j := fun e => h (funext e)
  push_neg at h'
  obtain ⟨j,hj⟩ := h'
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero
    (sub_ne_zero.mpr hj)⟩

def cost (D : ℕ) (x : I → ℝ) : ℝ := ∑ i, x i ^ (2*D+2)

theorem cost_nonneg (D : ℕ) (x : I → ℝ) : 0 ≤ cost D x := by
  have he : Even (2*D+2) := ⟨D+1,by omega⟩
  exact Finset.sum_nonneg (fun i _ => he.pow_nonneg (x i))

theorem cost_cont (D : ℕ) : Continuous (cost (I:=I) D) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).pow _

theorem sublevel (D : ℕ) (R : ℝ) : IsCompact {x : I → ℝ | cost D x ≤ R} := by
  have he : Even (2*D+2) := ⟨D+1,by omega⟩
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a:=fun _ : I => -(R+1)) (b:=fun _ => R+1))
    (isClosed_le (cost_cont D) continuous_const)
  intro x hx
  change cost D x ≤ R at hx
  have hr := (cost_nonneg _ _).trans hx
  have h (i : I) : |x i| ≤ R + 1 := by
    by_cases ha : 1 ≤ |x i|
    · have hh : x i ^ (2*D+2) ≤ cost D x :=
        Finset.single_le_sum (f:=fun j => x j ^ (2*D+2))
          (fun j _ => he.pow_nonneg (x j)) (Finset.mem_univ i)
      rw [← he.pow_abs] at hh
      have hpow := pow_le_pow_right₀ ha (show 1 ≤ 2*D+2 by omega)
      rw [pow_one] at hpow
      exact (hpow.trans (hh.trans hx)).trans (by linarith)
    · linarith
  exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

variable [DecidableEq I]

theorem cost_deriv (x : I → ℝ) (i : I) :
    HasDerivAt (fun s => cost D (vary x i s)) ((↑(2*D+2:ℕ):ℝ)*x i^(2*D+1)) 0 := by
  have h := HasDerivAt.sum (u:=Finset.univ) (fun j _ => (vary_deriv x i j).pow (2*D+2))
  simpa only [cost,vary_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Nat.add_sub_cancel] using h

/-- Each unconstrained direction gives an equation with a separated
leading power, independent of the other active coordinates. -/
theorem stationary (h : ∀ j, Poly D (fun x => F x j)) (y : J → ℝ) (t : ℝ) (i : I) :
    ∃ g, Poly (2*D) g ∧ ∀ x,
      IsLocalMin (fun s => cost D (vary x i s) + t * loss F y (vary x i s)) 0 →
        x i ^ (2*D+1) = g x := by
  obtain ⟨f,hf,df⟩ := (loss_poly h y).slope i
  let a := (↑(2*D+2:ℕ) : ℝ)
  refine ⟨_,hf.scale (-t/a), fun x hx => ?_⟩
  have ha : a ≠ 0 := by unfold a; positivity
  have he : a * x i ^ (2*D+1) + t * f x = 0 :=
    hx.hasDerivAt_eq_zero ((cost_deriv x i).add ((df x).const_mul t))
  field_simp
  linarith

end Feasibility.Grid
