import Feasibility.BlockBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Rotated small-ball estimates and independent trials

The orthogonal decomposition places the sampled span into the first
coordinates. A density bound in rotated coordinates controls the mass
in the resulting tube. Splitting off one independent trial and applying
Fubini gives the column bound used by `separated_mass`.
-/

noncomputable section
namespace Feasibility.BlockWitness
open Set MeasureTheory Module
open scoped RealInnerProductSpace ENNReal

variable {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Orthogonal coordinates adapted to a subspace. -/
theorem rotate (S : Submodule ℝ (Vec d)) :
    ∃ F : Vec d →ₗᵢ[ℝ] EuclideanSpace ℝ
        (Fin (finrank ℝ S) ⊕ Fin (finrank ℝ Sᗮ)),
      ∀ x ∈ S, ∀ j, F x (.inr j) = 0 := by
  let A := (stdOrthonormalBasis ℝ S).repr
  let B := (stdOrthonormalBasis ℝ Sᗮ).repr
  let F : Vec d →ₗ[ℝ] EuclideanSpace ℝ
      (Fin (finrank ℝ S) ⊕ Fin (finrank ℝ Sᗮ)) := {
    toFun := fun x => (WithLp.equiv 2 _).symm
      (Sum.elim (A (S.orthogonalProjection x)) (B (Sᗮ.orthogonalProjection x)))
    map_add' := by
      intro x y
      ext i
      cases i <;> simp
    map_smul' := by
      intro c x
      ext i
      cases i <;> simp }
  have hnorm (x) : ‖F x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      Fintype.sum_sum_type]
    change (∑ i, ‖A (S.orthogonalProjection x) i‖ ^ 2) +
      (∑ i, ‖B (Sᗮ.orthogonalProjection x) i‖ ^ 2) = _
    rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2,
      A.norm_map, B.norm_map, Submodule.norm_sq_eq_add_norm_sq_projection x S]
  refine ⟨⟨F, hnorm⟩, fun x hx j => ?_⟩
  change B (Sᗮ.orthogonalProjection x) j = 0
  rw [Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero (S.le_orthogonal_orthogonal hx), map_zero]
  rfl

/-- The normalized rotated density bound can be tested on boxes. -/
def RotatedDensity (ν : Measure Ω) (b : Ω → Vec d) (K : ℝ) :=
  ∀ a c : ℕ, a + c = d →
    ∀ F : Vec d →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin a ⊕ Fin c),
      BoxDensity ν (fun ω i => F (b ω) i) K

/-- A t-tube about any span of dimension at most r costs at most the
volume of a box with r wide coordinates and d-r thin ones. -/
theorem subspace_tube (S : Submodule ℝ (Vec d)) (b : Ω → Vec d) {K R t : ℝ}
    (hS : finrank ℝ S ≤ r) (hr : r ≤ d) (hK : 0 ≤ K)
    (ht : 0 ≤ t) (htR : t ≤ R) (hb : ∀ ω, ‖b ω‖ ≤ R)
    (hdensity : RotatedDensity ν b K) :
    ν.real {ω | ∃ y ∈ S, ‖b ω - y‖ < t} ≤ K * ((2 * R) ^ r * (2 * t) ^ (d-r)) := by
  obtain ⟨F, hF⟩ := rotate S
  have hdim : finrank ℝ S + finrank ℝ Sᗮ = d := by
    rw [S.finrank_add_finrank_orthogonal]
    exact finrank_euclideanSpace_fin
  refine (tube_mass (fun ω i => F (b ω) i) (ht.trans htR) ht
    (hdensity _ _ hdim F) _ ?_ ?_).trans ?_
  · intro ω _ i
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans ((F.norm_map _).le.trans (hb ω))
  · rintro ω ⟨y, hy, hlt⟩ j
    have he := (PiLp.norm_apply_le (F (b ω - y)) (.inr j)).trans
      ((F.norm_map _).le.trans hlt.le)
    rw [map_sub, PiLp.sub_apply, hF y hy, sub_zero, Real.norm_eq_abs] at he
    exact he
  · apply mul_le_mul_of_nonneg_left _ hK
    have hc : finrank ℝ Sᗮ = r - finrank ℝ S + (d - r) := by omega
    rw [hc, pow_add, ← mul_assoc]
    have hstep := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * t)
      (by linarith : 2 * t ≤ 2 * R) (r - finrank ℝ S)
    have hR := ht.trans htR
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (2 * R) ^ finrank ℝ S * (2 * R) ^ (r - finrank ℝ S) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hS]

end Feasibility.BlockWitness
