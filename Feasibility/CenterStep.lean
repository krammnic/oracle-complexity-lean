import Feasibility.CenterLocal

/-! # The tangent estimate and one actual step of the center update -/
noncomputable section
namespace Feasibility.Center
open Matrix Progress Determinant Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {A U : ℝ} {l : d → ℝ} {S : State d ι} {N : Matrix ι d ℝ}
variable {M K : Matrix d d ℝ} {v u : d → ℝ}

def base (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ) :=
  metric l N S.s S.z A S.h

def initial (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ) :=
  gradient l S.X S.z S.a N S.r S.s A S.h

theorem grad_zero (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ) :
    gradAt S l N A 0 = initial S l N A := by
  have he : sl S N 0 = S.s := by ext i; simp [sl]
  simp [gradAt,initial,he,level]

/-- Comparison with the tangent at the position just after the edit.
This uses nonnegative remainders for the actual row and cap terms. -/
theorem tangent (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A) (hv : Local S N v) :
    S.value l N U A + v ⬝ᵥ initial S l N A ≤ valueAt S l N U A v := by
  have he := gradient_form l v S.X S.z S.a N S.r S.s (sl S N v) S.reference S.slack
    (fun i => by rw [sl,add_sub_cancel_left]) (A := A) S.hpos
    (show S.z ⬝ᵥ v = level S v - S.h by rw [level,add_sub_cancel_left])
    (show S.a ⬝ᵥ v = affine S v - S.T by rw [affine,add_sub_cancel_left])
  have hr : 0 ≤ ridgeSq l v := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hl _).le (sq_nonneg _)
  have hc : cap U A S.h + capSlope A S.h (level S v) ≤ cap U A (level S v) := by
    have H := cap_growth hU hA S.hpos hv.pos.1 (abs_nonneg _) (le_abs_self _)
    have hcap := (sq_nonneg _).trans (cap_metric_lower S.hpos hA (level S v))
    exact (le_add_of_nonneg_right
      (mul_nonneg (rate_nonneg (abs_nonneg _)) hcap)).trans H
  have hrow (i : ι) :
      row (score l (slackRows N S.r) i) (S.ρ i) (S.r i) (S.s i) +
      Endpoint.slope (score l (slackRows N S.r) i) (S.r i) (S.s i) (sl S N v i) ≤
      row (score l (slackRows N S.r) i) (S.ρ i) (S.r i) (sl S N v i) := by
    have H := row_growth (projection_row hl (slackRows N S.r) i).2.1
      (S.shift i) (S.reference i) (S.slack i) (hv.pos.2 i) (abs_nonneg _) (le_abs_self _)
    exact (le_add_of_nonneg_right
      (mul_nonneg (rate_nonneg (abs_nonneg _)) (sq_nonneg _))).trans H
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [Finset.sum_add_distrib] at hsum
  rw [initial,he,State.value,valueAt,potential,potential,change]
  linarith only [hr,hc,hsum]

/-- The state obtained by transporting the center while keeping all
reference data fixed. -/
def moved (S : State d ι) (N : Matrix ι d ℝ) (v : d → ℝ) (hv : Local S N v) :
    State d ι where
  X := S.X + v
  z := S.z
  a := S.a
  T := affine S v
  h := level S v
  ρ := S.ρ
  r := S.r
  s := sl S N v
  hpos := hv.pos.1
  shift := S.shift
  reference := S.reference
  slack := hv.pos.2

omit [DecidableEq d] [Fintype ι] in
theorem moved_slack (hv : Local S N v) (y : d → ℝ) :
    (moved S N v hv).slackAt N y = S.slackAt N y := by
  ext i
  simp only [State.slackAt,moved,sl,sub_add_eq_sub_sub,mulVec_sub,Pi.sub_apply]
  ring

omit [DecidableEq d] [Fintype ι] in
theorem moved_cap (hv : Local S N v) (y : d → ℝ) :
    (moved S N v hv).capAt y = S.capAt y := by
  simp only [State.capAt,moved,level,sub_add_eq_sub_sub,dotProduct_sub]
  ring

omit [DecidableEq d] [Fintype ι] in
theorem moved_affine (hv : Local S N v) (y : d → ℝ) :
    (moved S N v hv).affineAt y = S.affineAt y := by
  simp only [State.affineAt,moved,affine,sub_add_eq_sub_sub,dotProduct_sub]
  ring

/-- Symmetry and the two factor-two comparisons with the fixed model. -/
structure Model (K M : Matrix d d ℝ) : Prop where
  symm : M.IsHermitian
  low : ∀ x : d → ℝ, x ⬝ᵥ K *ᵥ x ≤ 2*(x ⬝ᵥ M *ᵥ x)
  high : ∀ x : d → ℝ, x ⬝ᵥ M *ᵥ x ≤ 2*(x ⬝ᵥ K *ᵥ x)

omit [DecidableEq d] in
theorem Model.pos (hm : Model K M) (hK : K.PosDef) : M.PosDef := by
  refine ⟨hm.symm, ?_⟩
  intro x hx
  have hh := hK.2 x hx
  rw [star_trivial] at hh ⊢
  linarith only [hm.low x,hh]

omit [DecidableEq d] in
theorem Model.self (hK : K.PosDef) : Model K K :=
  ⟨hK.1,fun v => by linarith only [form_nonneg hK v],
    fun v => by linarith only [form_nonneg hK v]⟩

omit [DecidableEq d] in
theorem Model.near (hm : Model K M) (hM : M.PosDef) (x : d → ℝ) :
    primal K x ≤ 2*primal M x := by
  unfold primal
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (form_nonneg hM x)]
  linarith only [hm.low x,form_nonneg hM x]

theorem Model.final (hm : Model (base S l N A) M) (hl : ∀ j, 0 < l j)
    (hA : 0 ≤ A) (hv : Local S N v) (x : d → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ 4*(x ⬝ᵥ metricAt S l N A v *ᵥ x) := by
  have hh := metric_bounds hl S.z N (sl S N v) S.slack hv.2 hA S.hpos hv.1 x
  have hh' := hm.high x
  unfold base at hh'
  unfold metricAt
  linarith only [hh.1,hh']

theorem secant_update (hl : ∀ j, 0 < l j) (hA : 0 ≤ A)
    (hm : Model (base S l N A) M)
    (hv : Local S N v) (hu : Local S N u)
    (hstep : u = v - (1/8:ℝ) • (M⁻¹ *ᵥ gradAt S l N A v)) :
    ∃ H : Matrix d d ℝ, H.IsHermitian ∧
      (∀ x : d → ℝ, c/8*(x ⬝ᵥ M *ᵥ x) ≤ x ⬝ᵥ H *ᵥ x) ∧
      (∀ x : d → ℝ, x ⬝ᵥ H *ᵥ x ≤ 8*(x ⬝ᵥ M *ᵥ x)) ∧
      gradAt S l N A u = gradAt S l N A v -
        (1/8:ℝ) • (H *ᵥ M⁻¹ *ᵥ gradAt S l N A v) := by
  let H := secant l S.z N S.r (sl S N v) (sl S N u) A (level S v) (level S u)
  have bounds (x : d → ℝ) := secant_bounds hl S.z N S.r (sl S N v) (sl S N u)
    S.slack S.reference hv.2 hu.2 hA S.hpos hv.1 hu.1 M x (hm.low x) (hm.high x)
  refine ⟨H,shape_symm _ _ _ _ _,fun x => (bounds x).1,fun x => (bounds x).2,?_⟩
  have he := gradient_step l (S.X+v) S.z S.a N S.r (sl S N v) (sl S N u) (u-v) A
    S.reference hv.pos.2 hu.pos.2 hv.pos.1 hu.pos.1
    (fun i => by rw [sl,sl,mulVec_sub,Pi.sub_apply]; ring)
    (by rw [level,level,dotProduct_sub]; ring)
  rw [add_assoc,add_sub_cancel] at he
  have hi : u-v = -((1/8:ℝ) • (M⁻¹ *ᵥ gradAt S l N A v)) := by rw [hstep]; abel
  rw [hi,mulVec_neg,mulVec_smul,←sub_eq_add_neg] at he
  exact he

end Feasibility.Center
