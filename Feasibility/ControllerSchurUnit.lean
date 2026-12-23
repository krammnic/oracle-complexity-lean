import Feasibility.ControllerSchur

/-! # Nonsymmetric nonsingular matrices in the exact arithmetic model -/
noncomputable section
namespace Feasibility.Schedule.Schur
open Matrix
open scoped Matrix ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d] {X : Matrix d d ℝ}

theorem gram_pos (hX : IsUnit X) : (Xᵀ * X).PosDef := by
  constructor
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_conjTranspose_mul_self X).1
  · intro x hx
    have hn : X *ᵥ x ≠ 0 := by
      intro he
      apply hx
      apply Matrix.mulVec_injective_iff_isUnit.mpr hX
      rwa [Matrix.mulVec_zero]
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec x Xᵀ, vecMul_transpose]
    exact Woodbury.normSq_pos hn

/-- The two additional full products let us use only nonsingularity of
the small Woodbury system. This is an exact-real identity. -/
theorem reduction_unit (hd : 0 < Fintype.card d) {c : ℝ} (hc : 1 ≤ c) :
    ∃ k, (∀ X : Matrix d d ℝ, IsUnit X → invert k (Xᵀ * X) * Xᵀ = X⁻¹) ∧
      work c k + 2 * rebuild c (Fintype.card d) ≤ rebuild (98*c) (Fintype.card d) := by
  obtain ⟨k, hk, hw⟩ := reduction hd hc
  refine ⟨k, ?_, ?_⟩
  · intro X hX
    have hg := gram_pos hX
    rw [hk _ hg]
    symm
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hg.det_pos.ne'.isUnit]
  · unfold rebuild at *
    linarith only [hw]

theorem reduction_positive (hd : 0 < Fintype.card d) {c : ℝ} (hc : 1 ≤ c) :
    ∃ k, (∀ X : Matrix d d ℝ, Woodbury.Positive X → invert k (Xᵀ * X) * Xᵀ = X⁻¹) ∧
      work c k + 2 * rebuild c (Fintype.card d) ≤ rebuild (98*c) (Fintype.card d) := by
  obtain ⟨k,hk,hw⟩ := reduction_unit hd hc
  exact ⟨k,fun X hX => hk X hX.unit,hw⟩

end Feasibility.Schedule.Schur
