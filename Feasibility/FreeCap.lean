import Feasibility.FreeInsert

/-! # Lowering the upper level in the unrestricted query model -/
noncomputable section
namespace Feasibility.Free
open Determinant Endpoint Edits Matrix
open scoped Matrix

section Scalar
variable {U A t R s u q : ℝ}

/-- The vertical part of the ridge pays for the logarithmic cap even
if the initial point is arbitrarily far below the initial ceiling. -/
theorem initial_cap (hU : 0 < U) (hA : 0 ≤ A) (ht : 0 < -A-t) (hR : t^2/U^2 ≤ R) :
    0 ≤ R/2 + cap U A (-A-t) := by
  have hh := Real.one_sub_inv_le_log_of_pos (div_pos hU ht)
  rw [inv_div] at hh
  have hm := div_le_div_of_nonneg_right (show -A-t ≤ -t by linarith) hU.le
  rw [neg_div] at hm
  rw [← div_pow] at hR
  unfold cap
  linarith only [hh,hm,hR,sq_nonneg (t/U+1),div_nonneg hA ht.le]

/-- At every remaining feasible point the gain dominates the product
of the level displacement and the absolute cap slope. -/
theorem lower_cap (hU : 0 < U) (hA : 0 ≤ A) (hq : 0 ≤ q) (hs : 0 < s-q) :
    cap U A s + q*(1/s + A/s^2) ≤ cap U A (s-q) := by
  have hp : 0 < s := by linarith
  have hd : rel s (s-q) ≤ 0 := by
    rw [rel,sub_nonpos,div_le_iff₀ hp]
    linarith
  have he : capSlope A s (s-q) = q*(1/s + A/s^2) := by
    unfold capSlope rel
    field_simp
    ring
  have hh := cap_growth hU hA hp hs le_rfl hd
  rw [he] at hh
  exact (le_add_of_nonneg_right (mul_nonneg (rate_nonneg le_rfl)
    ((sq_nonneg _).trans (cap_metric_lower hp hA (s-q))))).trans hh

theorem lower_near (hA : 0 ≤ A) (hu : 0 < u) (hs : 0 < s) (h : s ≤ 2*u) :
    1/32 ≤ 1/8*u^2/(u+A)*(1/s + A/s^2) := by
  have hh : 1/s + A/s^2 ≥ 1/(2*u) + A/(2*u)^2 :=
    add_le_add (one_div_le_one_div_of_le hs h)
      (div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_left₀ hs.le h 2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [show 0 < u^4 by positivity]

end Scalar

variable {ι d : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
namespace Data
variable (P : Data d ι) (x y : d → ℝ)

def decrease : Data d ι := {P with H := P.H - (1/8)*(P.h x)^2/(P.h x + P.A)}

omit [DecidableEq d] [Fintype ι] in
theorem decrease_h : (P.decrease x).h y = P.h y - (1/8)*(P.h x)^2/(P.h x + P.A) := by
  unfold decrease h
  dsimp only
  ring

omit [DecidableEq d] [Fintype ι] in
theorem decrease_ok (hx : P.ok x) : (P.decrease x).ok x := by
  refine ⟨hx.1, ?_⟩
  have hp := hx.2
  have hA := P.hA
  rw [P.decrease_h,sub_pos,div_lt_iff₀ (by positivity)]
  linarith only [mul_nonneg hp.le hA,sq_pos_of_pos hp]

theorem decrease_gain (hx : P.good x) (hy : (P.decrease x).ok y) :
    P.value x + gain ≤ (P.decrease x).value y := by
  let q := (1/8)*(P.h x)^2/(P.h x + P.A)
  have hq : 0 ≤ q := by
    have := P.hA
    have := hx.1.2
    unfold q
    positivity
  have ht := hy.2
  rw [P.decrease_h] at ht
  change 0 < P.h y - q at ht
  have hs : 0 < P.h y := by linarith
  have hy' : P.ok y := ⟨hy.1,hs⟩
  have hv : P.value y + q*(1/P.h y + P.A/(P.h y)^2) ≤ (P.decrease x).value y := by
    rw [value,value,P.decrease_h,add_assoc]
    exact add_le_add_left (lower_cap P.hU P.hA hq ht) _
  refine le_trans ?_ hv
  rcases le_total (P.dist x y) (1/2) with hd|hd
  · have hh := ((abs_le.mp (P.controls x y hx.1).2).2).trans hd
    rw [rel,sub_le_iff_le_add,div_le_iff₀ hx.1.2] at hh
    have hr := lower_near P.hA hx.1.2 hs (by linarith only [hh,hx.1.2])
    have he := hx.2 y hy'
    unfold q gain
    unfold tol at he
    linarith only [hr,he]
  · have hh := far hd (P.growth x y hx hy')
    have hA := P.hA
    exact (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ penalty by norm_num [penalty])
      (show 0 ≤ P.dist x y/1024 by linarith))).trans (hh.trans
        (le_add_of_nonneg_right (by positivity)))

end Data
end Feasibility.Free
