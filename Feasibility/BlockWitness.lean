import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separated trials and regular witnesses (Appendix E)

A column separated from the span of the others gives a bounded dual
vector. Summing the corresponding rank-one maps interpolates *all* the
right-hand sides of the matrix equations. This yields both the Frobenius
estimate in (det:near) and the surjectivity in (det:codim), without
having to choose a matrix pseudoinverse.
-/

noncomputable section
namespace Feasibility.BlockWitness
open scoped RealInnerProductSpace
open Module

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Mat (d : ℕ) := Vec d →ₗ[ℝ] Vec d

variable {d r : ℕ}

def others (b : Fin r → Vec d) (i : Fin r) : Submodule ℝ (Vec d) :=
  Submodule.span ℝ (b '' {j | j ≠ i})

/-- Each column stays at least distance t from the span of the others. -/
def Separated (b : Fin r → Vec d) (t : ℝ) : Prop :=
  ∀ i, ∀ y ∈ others b i, t ≤ ‖b i - y‖

/-- A bounded family of dual vectors from the orthogonal residuals. -/
theorem dual_vectors {b : Fin r → Vec d} {t : ℝ} (ht : 0 < t)
    (hb : Separated b t) :
    ∃ q : Fin r → Vec d, (∀ i j, ⟪q i, b j⟫ = if i = j then 1 else 0) ∧
      ∀ i, ‖q i‖ ≤ 1 / t := by
  let p (i : Fin r) : Vec d := (others b i).orthogonalProjection (b i)
  let z (i : Fin r) := b i - p i
  have hp (i : Fin r) : p i ∈ others b i :=
    ((others b i).orthogonalProjection (b i)).property
  have hz (i : Fin r) : t ≤ ‖z i‖ := hb i _ (hp i)
  have orth (i : Fin r) (y : Vec d) (hy : y ∈ others b i) : ⟪z i, y⟫ = 0 :=
    Submodule.orthogonalProjection_inner_eq_zero (b i) y hy
  refine ⟨fun i => (‖z i‖ ^ 2)⁻¹ • z i, ?_, ?_⟩
  · intro i j
    rw [real_inner_smul_left]
    by_cases hij : i = j
    · subst j
      have heq : ⟪z i, b i⟫ = ‖z i‖ ^ 2 := by
        calc
          _ = ⟪z i, z i⟫ := by
            conv_rhs => arg 2; change b i - p i
            rw [inner_sub_right, orth i _ (hp i), sub_zero]
          _ = _ := real_inner_self_eq_norm_sq _
      rw [if_pos rfl, heq, inv_mul_cancel₀ (pow_ne_zero _ (ht.trans_le (hz i)).ne')]
    · have hj : b j ∈ others b i := Submodule.subset_span ⟨j, Ne.symm hij, rfl⟩
      rw [orth i _ hj, mul_zero, if_neg hij]
  · intro i
    have hzi := ht.trans_le (hz i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hzi _)),
      sq, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hzi.ne', mul_one, ← one_div]
    exact one_div_le_one_div_of_le ht (hz i)

/-- The columns of a matrix, with their product Euclidean norm. -/
def columns (d : ℕ) : Mat d →ₗ[ℝ] PiLp 2 (fun _ : Fin d => Vec d) where
  toFun A := (WithLp.equiv 2 _).symm (fun j => A (EuclideanSpace.single j 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frobenius (A : Mat d) := ‖columns d A‖

def rankOne (q v : Vec d) : Mat d where
  toFun x := ⟪q, x⟫ • v
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' c x := by rw [inner_smul_right, mul_smul]; rfl

theorem frobenius_rankOne (q v : Vec d) :
    frobenius (rankOne q v) = ‖q‖ * ‖v‖ := by
  unfold frobenius
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2 _ q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖⟪q, EuclideanSpace.single j (1 : ℝ)⟫ • v‖ ^ 2 = _
  simp [EuclideanSpace.inner_single_right, norm_smul, mul_pow]

def interpolate (q v : Fin r → Vec d) : Mat d :=
  ∑ i, rankOne (q i) (v i)

theorem interpolate_apply {q b : Fin r → Vec d}
    (hq : ∀ i j, ⟪q i, b j⟫ = if i = j then 1 else 0)
    (v : Fin r → Vec d) (j : Fin r) : interpolate q v (b j) = v j := by
  unfold interpolate
  rw [LinearMap.sum_apply]
  change ∑ i, ⟪q i, b j⟫ • v i = v j
  simp [hq, ite_smul]

theorem frobenius_interpolate {q v : Fin r → Vec d} {t ε : ℝ} (ht : 0 < t)
    (hq : ∀ i, ‖q i‖ ≤ 1 / t) (hv : ∀ i, ‖v i‖ ≤ ε) :
    frobenius (interpolate q v) ≤ r * ε / t := by
  unfold frobenius interpolate
  rw [map_sum]
  calc
    _ ≤ ∑ i, ‖columns d (rankOne (q i) (v i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin r, 1 / t * ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      change frobenius _ ≤ _
      rw [frobenius_rankOne]
      exact mul_le_mul (hq i) (hv i) (norm_nonneg _) (one_div_nonneg.mpr ht.le)
    _ = _ := by simp [div_eq_mul_inv]; ring

/-- (det:near). Interpolation removes the residuals of all r witnesses
at once, with quantitative control in Frobenius norm. -/
theorem near {b w : Fin r → Vec d} {t δ : ℝ} (T : Mat d) (ht : 0 < t)
    (hb : Separated b t) (hw : ∀ i, ‖w i + T (b i)‖ ≤ 2 * δ) :
    ∃ U : Mat d, (∀ i, U (b i) = -w i) ∧ frobenius (U - T) ≤ 2 * r * δ / t := by
  obtain ⟨q, hq, hbound⟩ := dual_vectors ht hb
  let v (i : Fin r) := -(w i + T (b i))
  refine ⟨T + interpolate q v, ?_, ?_⟩
  · intro i
    rw [LinearMap.add_apply, interpolate_apply hq]
    simp [v, add_comm]
  · rw [add_sub_cancel_left, show 2 * (r : ℝ) * δ / t = r * (2 * δ) / t by ring]
    exact frobenius_interpolate ht hbound fun i => by simpa only [v, norm_neg] using hw i

/-- The KKT matrix at one trial is nonsingular if the constraint
Jacobian A has full row rank and the Hessian H is nondegenerate on
the tangent space ker A. The two assumptions concern the primal
problem only. The stationarity row is placed first. -/
theorem lagrange_bijective {p c : ℕ} (A : Vec p →ₗ[ℝ] Vec c)
    (At : Vec c →ₗ[ℝ] Vec p) (H : Mat p)
    (K : Vec p × Vec c →ₗ[ℝ] Vec p × Vec c)
    (hK : ∀ y l, K (y, l) = (H y + At l, A y))
    (hadj : ∀ l y, ⟪At l, y⟫ = ⟪l, A y⟫)
    (hrank : Function.Surjective A)
    (hH : ∀ y, A y = 0 → (∀ v, A v = 0 → ⟪H y, v⟫ = 0) → y = 0) :
    Function.Bijective K := by
  suffices h : Function.Injective K from ⟨h, LinearMap.surjective_of_injective h⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨y, l⟩ h
  rw [hK, Prod.mk_eq_zero] at h
  have hy : y = 0 := hH y h.2 fun v hv => by
    have hs := congrArg (fun x : Vec p => ⟪x, v⟫) h.1
    simpa [inner_add_left, hadj, hv] using hs
  have hl : At l = 0 := by simpa [hy] using h.1
  obtain ⟨w, hw⟩ := hrank l
  have hl' : l = 0 := by
    have hs := hadj l w
    rw [hw, hl, inner_zero_left] at hs
    exact inner_self_eq_zero.mp hs.symm
  rw [hy, hl']
  rfl

section Jacobian
variable {h : ℕ} {L : Type} [AddCommGroup L] [Module ℝ L]

/-- Free coordinates after fixing m = r and d = 2r, in order:
U, the r local primal/multiplier pairs, B, one copy of the shared
parameters, one tilt, and r free vectors in the complementary space. -/
abbrev Variables (d r h : ℕ) (L : Type) :=
  Mat d × (Fin r → L) × (Fin r → Vec d) × Vec h × Vec r × (Fin r → Vec r)

abbrev Equations (d r : ℕ) (L : Type) :=
  (Fin r → L) × (Fin r → Vec d)

/-- Restricted to variations of U and the local variables, the
linearization has diagonal local blocks and the evaluation map U ↦ UB.
All terms involving the other parameters can be arbitrary. -/
def BlockForm (J : Variables d r h L →ₗ[ℝ] Equations d r L)
    (b : Fin r → Vec d) (A : Fin r → L →ₗ[ℝ] L) : Prop :=
  ∀ U z, J (U, z, 0) = (fun i => A i (z i), fun i => U (b i) + (J (0, z, 0)).2 i)

/-- First solve the local equations. The remaining discrepancies in
UB + W can all be corrected by varying U alone. -/
theorem joint_surjective {b : Fin r → Vec d} {t : ℝ} (ht : 0 < t)
    (hb : Separated b t)
    {J : Variables d r h L →ₗ[ℝ] Equations d r L}
    {A : Fin r → L →ₗ[ℝ] L} (hJ : BlockForm J b A)
    (hA : ∀ i, Function.Surjective (A i)) : Function.Surjective J := by
  obtain ⟨q, hq, _⟩ := dual_vectors ht hb
  rintro ⟨x, y⟩
  choose z hz using fun i => hA i (x i)
  let v (i : Fin r) := y i - (J (0, z, 0)).2 i
  refine ⟨(interpolate q v, z, 0), ?_⟩
  rw [hJ]
  exact Prod.ext (funext hz) (funext fun i => by
    change interpolate q v (b i) + _ = y i
    rw [interpolate_apply hq]
    exact sub_add_cancel _ _)

variable [FiniteDimensional ℝ L]

set_option maxHeartbeats 500000 in
/-- (det:codim). Rank-nullity gives the exact dimension k' of the
linearized solution space. Sharing the h parameters across the r
copies saves at least d²/8 dimensions relative to the projected
coordinates (U,B), for every even d ≥ 8. -/
theorem codimension {b : Fin r → Vec d} {t : ℝ} (ht : 0 < t)
    (hb : Separated b t)
    {J : Variables d r h L →ₗ[ℝ] Equations d r L}
    {A : Fin r → L →ₗ[ℝ] L} (hJ : BlockForm J b A)
    (hA : ∀ i, Function.Surjective (A i))
    (hd : d = 2 * r) (hr : 4 ≤ r) (hh : 16 * h ≤ d ^ 2) :
    finrank ℝ (LinearMap.ker J) + r ^ 2 = d ^ 2 + d * r + h + r ∧
    8 * finrank ℝ (LinearMap.ker J) + d ^ 2 ≤ 8 * (d ^ 2 + d * r) := by
  have hdim := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (joint_surjective ht hb hJ hA),
    finrank_top] at hdim
  simp only [Variables, Equations, Mat, Vec, Module.finrank_prod,
    Module.finrank_linearMap, finrank_euclideanSpace_fin, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdim
  subst d
  constructor
  · linarith only [hdim]
  · linarith only [hdim, hh, Nat.mul_le_mul_left r hr]

end Jacobian
end Feasibility.BlockWitness
