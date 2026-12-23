import Feasibility.FreeCenter
import Feasibility.EditValue

/-! # The insertion geometry at a near minimizer -/
noncomputable section
namespace Feasibility.Free
open Determinant Endpoint Edits Matrix
open scoped Matrix
variable {ι d : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

theorem pairing {M : Matrix d d ℝ} (hm : M.PosDef) (a v : d → ℝ) :
    a ⬝ᵥ v ≤ dual M a * Real.sqrt (v ⬝ᵥ M *ᵥ v) := by
  obtain ⟨B, _, hB, _⟩ := simultaneous hm hm
  have H (x y : d → ℝ) :
      (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = x ⬝ᵥ M⁻¹ *ᵥ y := by
    rw [← hB, ← mulVec_mulVec, dotProduct_mulVec x B, ← mulVec_transpose]
  have hid (y : d → ℝ) : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ M *ᵥ v) = y ⬝ᵥ v := by
    rw [H, mulVec_mulVec, M.nonsing_inv_mul hm.det_pos.ne'.isUnit, one_mulVec]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (Bᵀ *ᵥ a) (Bᵀ *ᵥ M *ᵥ v)
  simp only [sq] at hc
  change (Bᵀ *ᵥ a) ⬝ᵥ (Bᵀ *ᵥ M *ᵥ v) ≤
    Real.sqrt ((Bᵀ *ᵥ a) ⬝ᵥ (Bᵀ *ᵥ a)) *
      Real.sqrt ((Bᵀ *ᵥ M *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ M *ᵥ v)) at hc
  rw [hid,hid,H,dotProduct_comm (M *ᵥ v) v] at hc
  exact hc

namespace Data
variable (P : Data d ι) (x y a : d → ℝ)
def width := 1024 * dual (P.mat x) a
theorem width_pos (ha : a ≠ 0) : 0 < P.width x a :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (quad_pos (P.posdef x) ha))

theorem dot_bound : a ⬝ᵥ (y-x) ≤ P.width x a*(P.dist x y/1024) := by
  have hh := pairing (P.posdef x) a (y-x)
  have he : Real.sqrt ((y-x) ⬝ᵥ P.mat x *ᵥ (y-x)) ≤ P.dist x y :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  apply hh.trans
  rw [width]
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ dual (P.mat x) a from Real.sqrt_nonneg _)).trans_eq
    (by ring)

theorem compare (hx : P.ok x) (hy : P.ok y) (hd : P.dist x y ≤ 1/2) :
    dual (P.mat x) a ≤ 2 * dual (P.mat y) a := by
  apply dual_compare (P.posdef y) (P.posdef x) a (by norm_num)
  intro v
  rw [mat,mat,gram_form,gram_form,mul_add,Finset.mul_sum]
  have hr : 0 ≤ ridgeSq P.l v := Finset.sum_nonneg fun i _ =>
    mul_nonneg (P.hl i).le (sq_nonneg _)
  apply add_le_add (by linarith only [hr])
  apply Finset.sum_le_sum
  intro i _
  have hx' := hx.1 i
  have hy' := hy.1 i
  have hh := (abs_le.mp (((P.controls x y hx).1 i).trans hd)).1
  rw [rel,le_sub_iff_add_le,le_div_iff₀ hx'] at hh
  have hi : P.s x i ≤ 2*P.s y i := by linarith
  have hsc (z : d → ℝ) : (slackRows P.M (P.s z) *ᵥ v) i =
      (P.M *ᵥ v) i / P.s z i := by
    simp only [slackRows,mulVec,dotProduct,of_apply,div_mul_eq_mul_div,Finset.sum_div]
  rw [hsc,hsc,div_pow,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := pow_le_pow_left₀ hx'.le hi 2
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ((P.M *ᵥ v) i))]

theorem charge (hx : P.ok x) (hy : P.ok y) (hd : P.dist x y ≤ 1/2)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2*P.width x a) :
    1/100000000 ≤ Real.log (1+quad (P.mat y) (scaled a t))/2 := by
  have hc := P.compare x y a hx hy hd
  rw [width] at ht'
  have hu : t ≤ 4096 * dual (P.mat y) a := by linarith
  have hq := quad_nonneg (P.posdef y) a
  have he := pow_le_pow_left₀ ht.le hu 2
  unfold quad at hq
  rw [mul_pow,dual,Real.sq_sqrt hq] at he
  have hv : 1/16777216 ≤ quad (P.mat y) (scaled a t) := by
    rw [scaled,quad_scale,inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    change _ ≤ _ * quad (P.mat y) a at he
    linarith only [he]
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 1+1/16777216) (add_le_add_left hv 1)
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1+1/16777216)⁻¹)
  rw [Real.log_inv] at h1
  linarith only [hl,h1]

end Data
end Feasibility.Free
