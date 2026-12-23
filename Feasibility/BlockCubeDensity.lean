import Feasibility.BlockCube
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Density constants for the independent data of Appendix E

The joint bound is uniform over all descriptions and starting states.
It also holds when additional randomness enters a trial and its vector
marginal stays uniform.
-/
noncomputable section
namespace Feasibility.BlockWitness.Cube
open MeasureTheory Set Module
open scoped ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem rotated (d : ℕ) : RotatedDensity (trial d) vector 1 := by
  intro a c h F
  have he : finrank ℝ (Vec d) = finrank ℝ (EuclideanSpace ℝ (Fin a ⊕ Fin c)) := by
    simp [Vec, h]
  let G := F.toLinearIsometryEquiv he
  let f := (WithLp.equiv 2 ((Fin a ⊕ Fin c) → ℝ)) ∘ G ∘
    (WithLp.equiv 2 (Fin d → ℝ)).symm
  have hf : MeasurePreserving f volume volume :=
    (PiLp.volume_preserving_equiv _).comp
      (G.measurePreserving.comp (PiLp.volume_preserving_equiv_symm _))
  intro z t ht
  apply (rotated_box (s := 1) zero_lt_one hf z t ht).trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

theorem matrix_density (hd : 0 < d) :
    BoxDensity (matrixLaw hd) (fun u (i : Fin d × Fin d) => matrix u (EuclideanSpace.single i.1 1) i.2)
      ((2*(d:ℝ)^2)^(d^2)) := by
  have h : (2*width d)⁻¹ = 2*(d:ℝ)^2 := by
    unfold width
    field_simp
    ring
  simp only [entry]
  have hdens := density (Fin d × Fin d) (width_pos hd)
  rw [← inv_pow, h, Fintype.card_prod, Fintype.card_fin, ← sq] at hdens
  exact hdens

theorem trial_density (d : ℕ) :
    BoxDensity (trial d) (fun ω i => vector ω i) 1 := by
  intro z t ht
  apply (density (Fin d) zero_lt_one z t ht).trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

theorem column_density (r : ℕ) {b : Ω → Vec d}
    (hb : BoxDensity ν (fun ω i => b ω i) 1) :
    BoxDensity (iid ν r) (fun ω (i : Fin r × Fin d) => b (ω i.1) i.2) 1 := by
  intro z a ha
  let B (i : Fin r) := {x : Ω | ∀ j, |b x j - z (i,j)| ≤ a (i,j)}
  have he : {ω : Fin r → Ω | ∀ i : Fin r × Fin d,
      |b (ω i.1) i.2 - z i| ≤ a i} = univ.pi B := by
    ext ω
    simp [B, Set.mem_pi]
  rw [he, measureReal_def, iid, Measure.pi_pi, ENNReal.toReal_prod, one_mul, box_volume z a ha,
    Fintype.prod_prod_type]
  refine Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) ?_
  intro i _
  have h := hb (fun j => z (i,j)) (fun j => a (i,j)) (fun j => ha (i,j))
  rw [one_mul, box_volume _ _ (fun j => ha (i,j))] at h
  exact h

theorem joint_with (hd : 0 < d) (r : ℕ) {b : Ω → Vec d}
    (hb : BoxDensity ν (fun ω i => b ω i) 1) :
    BoxDensity ((matrixLaw hd).prod (iid ν r))
      (fun x => point (matrix x.1) (samples b r x.2)) ((2*(d:ℝ)^2)^(d^2)) := by
  intro z a ha
  let A := {u : MatrixDraw d | ∀ i : Fin d × Fin d,
    |matrix u (EuclideanSpace.single i.1 1) i.2 - z (.inl i)| ≤ a (.inl i)}
  let B := {ω : Fin r → Ω | ∀ i : Fin r × Fin d,
    |b (ω i.1) i.2 - z (.inr i)| ≤ a (.inr i)}
  have he : {x : MatrixDraw d × (Fin r → Ω) |
      ∀ i, |point (matrix x.1) (samples b r x.2) i - z i| ≤ a i} = A ×ˢ B := by
    ext x
    exact Sum.forall
  rw [he, measureReal_prod_prod, box_volume z a ha, Fintype.prod_sum_type, ← mul_assoc]
  have hA := matrix_density hd (fun i => z (.inl i)) (fun i => a (.inl i))
    (fun i => ha (.inl i))
  have hB := column_density r hb (fun i => z (.inr i)) (fun i => a (.inr i))
    (fun i => ha (.inr i))
  rw [box_volume _ _ (fun i => ha (.inl i))] at hA
  rw [one_mul, box_volume _ _ (fun i => ha (.inr i))] at hB
  exact mul_le_mul hA hB measureReal_nonneg (measureReal_nonneg.trans hA)

theorem joint (hd : 0 < d) (r : ℕ) :
    BoxDensity ((matrixLaw hd).prod (iid (trial d) r))
      (fun x => point (matrix x.1) (samples vector r x.2)) ((2*(d:ℝ)^2)^(d^2)) :=
  joint_with hd r (b := vector) (trial_density d)

end Feasibility.BlockWitness.Cube
