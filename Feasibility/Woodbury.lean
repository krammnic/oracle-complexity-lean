import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Inverse updates for the deterministic snapshot schedule

All matrices in this file are finite real matrices. The proofs use strict
positivity of quadratic forms. This property alone suffices for invertibility.
In particular, no inverse of a small inner matrix is assumed to exist.
-/

noncomputable section
namespace Feasibility.Woodbury

open Matrix
open scoped Matrix

variable {d r : Type*} [Fintype d] [Fintype r]

/-- Positivity on nonzero vectors. We do not need to assume symmetry. -/
def Positive (S : Matrix d d ℝ) : Prop :=
  ∀ x : d → ℝ, x ≠ 0 → 0 < x ⬝ᵥ S *ᵥ x

theorem normSq_pos {x : d → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

theorem normSq_nonneg (x : d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)

theorem Positive.nonneg {S : Matrix d d ℝ} (h : Positive S)
    (x : d → ℝ) : 0 ≤ x ⬝ᵥ S *ᵥ x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (h _ hx).le

theorem Positive.add_batch {S : Matrix d d ℝ} (h : Positive S)
    (U : Matrix d r ℝ) : Positive (S + U * Uᵀ) := by
  intro x hx
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec x U,
    mulVec_transpose]
  exact add_pos_of_pos_of_nonneg (h _ hx) (normSq_nonneg _)

/-- Initial diagonal regularization. -/
theorem diagonal_positive [DecidableEq d] {v : d → ℝ} (hv : ∀ i, 0 < v i) :
    Positive (diagonal v) := by
  intro x hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hid : x ⬝ᵥ diagonal v *ᵥ x = ∑ j, v j * (x j)^2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [mulVec_diagonal]
    ring
  rw [hid]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hv j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hv i) (sq_pos_of_ne_zero hi)⟩

section Inversion
variable [DecidableEq d] [DecidableEq r]

theorem Positive.unit {S : Matrix d d ℝ} (h : Positive S) : IsUnit S := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  by_contra hn
  have hp := h _ (sub_ne_zero.mpr hn)
  rw [mulVec_sub, he, sub_self, dotProduct_zero] at hp
  exact lt_irrefl _ hp

theorem Positive.solve {S : Matrix d d ℝ} (h : Positive S) (y : d → ℝ) :
    S *ᵥ (S⁻¹ *ᵥ y) = y := by
  rw [mulVec_mulVec, S.mul_nonsing_inv (S.isUnit_iff_isUnit_det.mp h.unit), one_mulVec]

/-- The small inner matrix in an addition batch has positive quadratic form. -/
theorem inner_add {S : Matrix d d ℝ} (h : Positive S) (U : Matrix d r ℝ) :
    Positive (1 + Uᵀ * S⁻¹ * U) := by
  intro x hx
  let z := S⁻¹ *ᵥ (U *ᵥ x)
  have hz : S *ᵥ z = U *ᵥ x := h.solve _
  rw [add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Uᵀ, vecMul_transpose]
  apply add_pos_of_pos_of_nonneg (normSq_pos hx)
  change 0 ≤ (U *ᵥ x) ⬝ᵥ z
  rw [← hz, dotProduct_comm]
  exact h.nonneg _

/-- For a deletion batch, the smaller system stays positive because the retained
matrix is positive. The proof completes the square, with z = S⁻¹ U x. -/
theorem inner_remove {S : Matrix d d ℝ} (U : Matrix d r ℝ) (h : Positive S)
    (hret : Positive (S - U * Uᵀ)) : Positive (1 - Uᵀ * S⁻¹ * U) := by
  intro x hx
  let z := S⁻¹ *ᵥ (U *ᵥ x)
  have hz : S *ᵥ z = U *ᵥ x := h.solve _
  have hid : x ⬝ᵥ (1 - Uᵀ * S⁻¹ * U) *ᵥ x =
      z ⬝ᵥ (S - U * Uᵀ) *ᵥ z + (x - Uᵀ *ᵥ z) ⬝ᵥ (x - Uᵀ *ᵥ z) := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    change x ⬝ᵥ (x - Uᵀ *ᵥ z) = _
    rw [sub_mulVec, hz, ← mulVec_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_sub, dotProduct_mulVec z U, dotProduct_mulVec z U,
      mulVec_transpose, dotProduct_comm (x) (z ᵥ* U)]
    ring
  rw [hid]
  by_cases hz0 : z = 0
  · simpa only [hz0, mulVec_zero, zero_dotProduct, zero_add, sub_zero] using normSq_pos hx
  · exact add_pos_of_pos_of_nonneg (hret z hz0) (normSq_nonneg _)

/-- Woodbury's formula for inserting an arbitrary batch of scaled rows. -/
theorem insert_batch {S : Matrix d d ℝ} (h : Positive S) (U : Matrix d r ℝ) :
    (S + U * Uᵀ)⁻¹ =
      S⁻¹ - S⁻¹ * U * (1 + Uᵀ * S⁻¹ * U)⁻¹ * Uᵀ * S⁻¹ := by
  have hone : (1 : Matrix r r ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (one_mul 1)
  have hu : IsUnit ((1 : Matrix r r ℝ)⁻¹ + Uᵀ * S⁻¹ * U) := by
    rw [hone]
    exact (inner_add h U).unit
  simpa only [Matrix.mul_one, hone] using Matrix.add_mul_mul_inv_eq_sub
    S U 1 Uᵀ h.unit isUnit_one hu

/-- Woodbury's formula for deleting an arbitrary batch of scaled rows.
The only assumption is positivity after the batch. -/
theorem remove_batch {S : Matrix d d ℝ} (U : Matrix d r ℝ)
    (hret : Positive (S - U * Uᵀ)) :
    (S - U * Uᵀ)⁻¹ =
      S⁻¹ + S⁻¹ * U * (1 - Uᵀ * S⁻¹ * U)⁻¹ * Uᵀ * S⁻¹ := by
  have h : Positive S := by simpa only [sub_add_cancel] using hret.add_batch U
  have hone : (1 : Matrix r r ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (one_mul 1)
  have hu : IsUnit ((1 : Matrix r r ℝ)⁻¹ + (-Uᵀ) * S⁻¹ * U) := by
    rw [hone, Matrix.neg_mul, Matrix.neg_mul, ← sub_eq_add_neg]
    exact (inner_remove U h hret).unit
  simpa only [Matrix.mul_one, hone, Matrix.neg_mul, Matrix.mul_neg,
    sub_neg_eq_add, ← sub_eq_add_neg] using Matrix.add_mul_mul_inv_eq_sub
    S U 1 (-Uᵀ) h.unit isUnit_one hu

end Inversion

section Gram
variable [DecidableEq r]

/-- A fixed positive ridge can include the extra scalar curvature used for
smooth objectives. A common B lists the rows active at the request time. -/
def weightedGram (A : Matrix d d ℝ) (B : Matrix r d ℝ) (v : r → ℝ) :=
  A + Bᵀ * diagonal v * B

theorem weightedGram_form (A : Matrix d d ℝ) (B : Matrix r d ℝ)
    (v : r → ℝ) (x : d → ℝ) :
    x ⬝ᵥ weightedGram A B v *ᵥ x =
      x ⬝ᵥ A *ᵥ x + ∑ i, v i * ((B *ᵥ x) i) ^ 2 := by
  rw [weightedGram, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Bᵀ, vecMul_transpose]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

theorem weightedGram_positive {A : Matrix d d ℝ} (hA : Positive A) (B : Matrix r d ℝ)
    {v : r → ℝ} (hv : ∀ i, 0 ≤ v i) : Positive (weightedGram A B v) := by
  intro x hx
  rw [weightedGram_form]
  exact add_pos_of_pos_of_nonneg (hA x hx)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg _))

/-- The factor on the common ridge is harmless since the factor is at least one. -/
theorem weightedGram_le {A : Matrix d d ℝ} (hA : Positive A) (B : Matrix r d ℝ)
    {v w : r → ℝ} {f : ℝ} (hf : 1 ≤ f) (hw : ∀ i, w i ≤ f * v i) (x : d → ℝ) :
    x ⬝ᵥ weightedGram A B w *ᵥ x ≤ f * (x ⬝ᵥ weightedGram A B v *ᵥ x) := by
  rw [weightedGram_form, weightedGram_form, mul_add, Finset.mul_sum]
  apply add_le_add (le_mul_of_one_le_left (hA.nonneg x) hf)
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)

/-- The snapshot guarantee in quadratic-form order. Here v are the true
weights, w the stored ones. This includes f = 5/4 at the finest level. -/
theorem snapshot_spectral {A : Matrix d d ℝ} (hA : Positive A) (B : Matrix r d ℝ)
    {v w : r → ℝ} {f : ℝ} (hf : 1 ≤ f) (hlo : ∀ i, v i ≤ f * w i)
    (hhi : ∀ i, w i ≤ f * v i) (x : d → ℝ) :
    (x ⬝ᵥ weightedGram A B v *ᵥ x) / f ≤ x ⬝ᵥ weightedGram A B w *ᵥ x ∧
    x ⬝ᵥ weightedGram A B w *ᵥ x ≤ f * (x ⬝ᵥ weightedGram A B v *ᵥ x) := by
  refine ⟨?_, weightedGram_le hA B hf hhi x⟩
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hf), mul_comm]
  exact weightedGram_le hA B hf hlo x

/-- Columns for one update, scaled by the square roots of their weights. -/
def batch (B : Matrix r d ℝ) (v : r → ℝ) :=
  Bᵀ * diagonal (fun i => Real.sqrt (v i))

omit [Fintype d] in
theorem batch_gram (A : Matrix d d ℝ) (B : Matrix r d ℝ)
    {v : r → ℝ} (hv : ∀ i, 0 ≤ v i) :
    A + batch B v * (batch B v)ᵀ = weightedGram A B v := by
  rw [batch, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
    ← Matrix.mul_assoc, Matrix.mul_assoc Bᵀ, Matrix.diagonal_mul_diagonal]
  simp only [Real.mul_self_sqrt (hv _), weightedGram]

/-- These operations take the *inverse* of the existing snapshot as input. -/
def dropInverse (P : Matrix d d ℝ) (U : Matrix d r ℝ) :=
  P + P * U * (1 - Uᵀ * P * U)⁻¹ * Uᵀ * P

def addInverse (P : Matrix d d ℝ) (U : Matrix d r ℝ) :=
  P - P * U * (1 + Uᵀ * P * U)⁻¹ * Uᵀ * P

/-- A complete snapshot transition. A contains the ridge and all unmodified
rows. B and C may have different numbers of rows. An updated weight is
represented in both batches, once at each weight. -/
theorem replace_rows {q : Type*} [Fintype q] [DecidableEq q] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : Positive A) (B : Matrix r d ℝ) (C : Matrix q d ℝ)
    {v : r → ℝ} {w : q → ℝ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) :
    addInverse (dropInverse (weightedGram A B v)⁻¹ (batch B v)) (batch C w) =
    (weightedGram A C w)⁻¹ := by
  rw [← batch_gram A B hv, ← batch_gram A C hw]
  have hret : Positive ((A + batch B v * (batch B v)ᵀ) - batch B v * (batch B v)ᵀ) := by
    rwa [add_sub_cancel_right]
  have hdrop := remove_batch (batch B v) hret
  rw [add_sub_cancel_right] at hdrop
  rw [dropInverse, ← hdrop, insert_batch hA]
  rfl

end Gram

/-- Scalar bound used to control the persistent log weights. -/
theorem log_ratio_sq {t : ℝ} (ht : 2 / 3 ≤ t) :
    (-2 * Real.log t) ^ 2 ≤ 9 * (t - 1) ^ 2 := by
  have hp : 0 < t := by linarith
  by_cases h : 1 ≤ t
  · have hh : (-2 * Real.log t) ^ 2 ≤ (3 * (t - 1)) ^ 2 := by
      apply sq_le_sq'
      · linarith [Real.log_le_sub_one_of_pos hp]
      · linarith [Real.log_nonneg h]
    nlinarith
  · have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hb
    have hu : t⁻¹ ≤ 1 + 3 / 2 * (1 - t) := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_not_ge h))]
    have hh : (-2 * Real.log t) ^ 2 ≤ (3 * (1 - t)) ^ 2 := by
      apply sq_le_sq'
      · linarith [Real.log_le_sub_one_of_pos hp]
      · linarith
    nlinarith

/-- If the sum of squared relative slack changes is at most 10⁻⁶, the
squared Euclidean drift of the corresponding log weights is at most 9·10⁻⁶. -/
theorem persistent_drift {s t : r → ℝ} (hs : ∀ i, 0 < s i)
    (hsmall : ∑ i, (t i / s i - 1) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2) :
    (∀ i, 0 < t i) ∧
    ∑ i, (Real.log ((t i ^ 2)⁻¹) - Real.log ((s i ^ 2)⁻¹)) ^ 2 ≤ (3 / 1000 : ℝ) ^ 2 := by
  have hlo : ∀ i, 2 / 3 ≤ t i / s i := by
    intro i
    have h := le_trans (Finset.single_le_sum (f := fun i => (t i / s i - 1) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)) hsmall
    nlinarith
  have ht : ∀ i, 0 < t i := by
    intro i
    have h := (le_div_iff₀ (hs i)).mp (hlo i)
    linarith [hs i]
  refine ⟨ht, ?_⟩
  calc
    _ ≤ ∑ i, 9 * (t i / s i - 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := log_ratio_sq (hlo i)
      rw [Real.log_div (ht i).ne' (hs i).ne'] at h
      rw [Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
      norm_num
      convert h using 2
      ring
    _ = 9 * ∑ i, (t i / s i - 1) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith

/-- Application to a step x measured in the full metric, with the rows of B
kept fixed during the movement. Restricting to any subset of persistent rows
cannot increase the sum of squares. -/
theorem drift_after_step [DecidableEq r] {A : Matrix d d ℝ} (hA : Positive A)
    (B : Matrix r d ℝ) (s t : r → ℝ) (hs : ∀ i, 0 < s i)
    (x : d → ℝ) (ht : ∀ i, t i = s i + (B *ᵥ x) i)
    (hstep : x ⬝ᵥ weightedGram A B (fun i => (s i ^ 2)⁻¹) *ᵥ x ≤ (1 / 1000 : ℝ) ^ 2)
    (persistent : Finset r) :
    (∀ i, 0 < t i) ∧
    ∑ i ∈ persistent, (Real.log ((t i ^ 2)⁻¹) - Real.log ((s i ^ 2)⁻¹)) ^ 2 ≤
      (3 / 1000 : ℝ) ^ 2 := by
  have hsmall : ∑ i, (t i / s i - 1) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    rw [weightedGram_form] at hstep
    calc
      _ = ∑ i, (s i ^ 2)⁻¹ * ((B *ᵥ x) i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ht i]
        field_simp [(hs i).ne']
      _ ≤ _ := by linarith [hA.nonneg x]
  obtain ⟨hpos, hsum⟩ := persistent_drift hs hsmall
  exact ⟨hpos, le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ persistent) (fun i _ _ => sq_nonneg _)) hsum⟩

end Feasibility.Woodbury
