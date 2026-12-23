import Feasibility.SurvivorVolume
import Mathlib.Tactic.FieldSimp

/-!
# Wide coordinate planes for the block adversary

At each new pivot, normalize the thin row to have pivot entry one.
It is a combination of the still unchanged rows of the current matrix.
Thus the determinant stays one throughout, and the final box estimate
uses exactly the factor (√d δ)^m.
-/

noncomputable section
namespace Feasibility.Survivors
open MeasureTheory Matrix Finset

variable {d m : ℕ} {P : Set (Space d)} {δ : ℝ}

def cube (d : ℕ) : Set (Space d) := Set.Icc (fun _ => -1/4) (fun _ => 1/4)

theorem cube_mass (d : ℕ) : volume.real (cube d) = (1/2:ℝ)^d := by
  unfold cube Measure.real
  rw [Real.volume_Icc_pi_toReal (by intro i; norm_num)]
  norm_num [one_div]
  rw [one_div, inv_pow]

def linear (v : Space d) : Space d →ₗ[ℝ] ℝ where
  toFun x := v ⬝ᵥ x
  map_add' := dotProduct_add v
  map_smul' a x := dotProduct_smul a v x

def InPlane (v : Space d) (E : Finset (Fin d)) := ∀ i ∉ E, v i = 0

def Wide (P : Set (Space d)) (E : Finset (Fin d)) (δ : ℝ) :=
  ∀ v : Space d, InPlane v E → (δ/2)^2 ≤ ∑ i, (v i)^2 →
    ∃ x ∈ P, ∃ y ∈ P, δ^2/2 ≤ linear v x - linear v y

private theorem pivot (hd : 1 ≤ d) (hδ : 0 < δ) (v : Space d)
    (hv : (δ/2)^2 ≤ ∑ i, (v i)^2) :
    ∃ i, δ/2 ≤ Real.sqrt d * |v i| := by
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => (v i)^2) univ_nonempty
  refine ⟨j,(sq_le_sq₀ (by positivity) (by positivity)).mp ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  exact hv.trans ((sum_le_sum hj).trans_eq (by simp))

private theorem thin_row (hd : 1 ≤ d) (hδ : 0 < δ) (E : Finset (Fin d))
    (hw : ¬Wide P E δ) :
    ∃ (j : Fin d) (u : Space d), j ∈ E ∧ u j = 1 ∧ InPlane u E ∧
      ∀ x ∈ P, ∀ y ∈ P, u ⬝ᵥ x - u ⬝ᵥ y ≤ Real.sqrt d * δ := by
  unfold Wide at hw
  push_neg at hw
  obtain ⟨v,hv,hv',ht⟩ := hw
  obtain ⟨j,hj⟩ := pivot hd hδ v hv'
  have hn : v j ≠ 0 := by
    intro hz
    rw [hz, abs_zero, mul_zero] at hj
    linarith
  refine ⟨j,(v j)⁻¹ • v, Classical.byContradiction fun h => hn (hv j h),
    inv_mul_cancel₀ hn, fun i hi => by simp [hv i hi], ?_⟩
  intro x hx y hy
  have hab : |v ⬝ᵥ x - v ⬝ᵥ y| ≤ δ^2/2 := by
    have ha : v ⬝ᵥ x - v ⬝ᵥ y < δ^2/2 := ht x hx y hy
    have hb : v ⬝ᵥ y - v ⬝ᵥ x < δ^2/2 := ht y hy x hx
    exact abs_le.mpr ⟨by linarith,ha.le⟩
  rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hn)]
  exact hab.trans (by linarith only [mul_le_mul_of_nonneg_right hj hδ.le])

private theorem thin_matrix (hd : 1 ≤ d) (hδ : 0 < δ) (hm : 2*m ≤ d)
    (hbad : ∀ E : Finset (Fin d), E.card = m → ¬Wide P E δ) (k : ℕ) (hk : k ≤ m) :
    ∃ (A : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)),
      S.card = k ∧ A.det = 1 ∧
      (∀ i ∉ S, A i = (1 : Matrix (Fin d) (Fin d) ℝ) i) ∧
      ∀ i ∈ S, ∀ x ∈ P, ∀ y ∈ P, A i ⬝ᵥ x - A i ⬝ᵥ y ≤ Real.sqrt d * δ := by
  induction k with
  | zero => exact ⟨1,∅,by simp⟩
  | succ k ih =>
    obtain ⟨A,S,hS,hA,hrow,hthin⟩ := ih (by omega)
    have hsize : m ≤ Sᶜ.card := by rw [card_compl, Fintype.card_fin,hS]; omega
    obtain ⟨E,he,he'⟩ := exists_subset_card_eq hsize
    obtain ⟨j,u,hj,hu,hu',hs⟩ := thin_row hd hδ E (hbad E he')
    have hj' := mem_compl.mp (he hj)
    have hcomb : ∑ i, u i • A i = u := by
      have eq (i : Fin d) : u i • A i = u i • (1 : Matrix (Fin d) (Fin d) ℝ) i := by
        by_cases hi : i ∈ E
        · rw [hrow i (mem_compl.mp (he hi))]
        · simp [hu' i hi]
      simp_rw [eq]
      ext l
      simp [Finset.sum_apply, Matrix.one_apply, mul_ite]
    refine ⟨A.updateRow j u, insert j S, by rw [card_insert_of_not_mem hj', hS], ?_, ?_, ?_⟩
    · have hdet := Matrix.det_updateRow_sum A j u
      rw [hcomb,hu,one_smul,hA] at hdet
      exact hdet
    · intro i hi
      simp only [mem_insert,not_or] at hi
      rw [updateRow_ne hi.1,hrow i hi.2]
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · rw [updateRow_self]
        exact hs
      · rw [updateRow_ne (show i ≠ j from fun e => hj' (e ▸ h))]
        exact hthin i h

private theorem box_bound {Q : Set (Space d)} (hk : IsCompact Q) (hne : Q.Nonempty)
    (w : Space d) (hw : ∀ i, ∀ x ∈ Q, ∀ y ∈ Q, x i - y i ≤ w i) :
    volume.real Q ≤ ∏ i, w i := by
  choose y hy hmin using fun i : Fin d =>
    hk.exists_isMinOn hne (continuous_apply i).continuousOn
  let a : Space d := fun i => y i i
  have hsub : Q ⊆ Set.Icc a (a+w) := by
    intro z hz
    exact ⟨fun i => hmin i hz, fun i => by
      change z i ≤ y i i + w i
      linarith only [hw i z hz (y i) (hy i)]⟩
  obtain ⟨z,hz⟩ := hne
  refine (measureReal_mono hsub isCompact_Icc.measure_lt_top.ne).trans_eq ?_
  unfold Measure.real
  rw [Real.volume_Icc_pi_toReal ((hsub hz).1.trans (hsub hz).2)]
  simp

/-- The plane is selected before the direction v is chosen. -/
theorem wide_plane (hd : 1 ≤ d) (hδ : 0 < δ) (hm : 2*m ≤ d) (hk : IsCompact P)
    (hp : P ⊆ cube d) (hbig : (Real.sqrt d * δ)^m < volume.real P) :
    ∃ E : Finset (Fin d), E.card = m ∧ Wide P E δ := by
  by_contra! hbad
  obtain ⟨A,S,hS,hA,hrow,hthin⟩ := thin_matrix hd hδ hm hbad m le_rfl
  let Q := A.toLin' '' P
  have hvol : volume.real Q = volume.real P := by
    unfold Q Measure.real
    rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin', hA]
    simp
  have hne := nonempty_of_measureReal_ne_zero
    (show volume.real Q ≠ 0 from ne_of_gt (hvol ▸ lt_of_le_of_lt (by positivity) hbig))
  let w : Space d := fun i => if i ∈ S then Real.sqrt d * δ else 1
  have hw (i : Fin d) : ∀ x ∈ Q, ∀ y ∈ Q, x i - y i ≤ w i := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [toLin'_apply, toLin'_apply]
    change A i ⬝ᵥ x - A i ⬝ᵥ y ≤ _
    by_cases hi : i ∈ S
    · exact (hthin i hi x hx y hy).trans_eq (if_pos hi).symm
    · rw [hrow i hi]
      change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) i - (1 *ᵥ y) i ≤ _
      rw [one_mulVec, one_mulVec, show w i = 1 by simp [w,hi]]
      have hx' : x i ≤ 1/4 := (hp hx).2 i
      have hy' : -1/4 ≤ y i := (hp hy).1 i
      linarith
  have h := box_bound (hk.image A.toLin'.continuous_of_finiteDimensional) hne w hw
  have he : ∏ i, w i = (Real.sqrt d * δ)^m := by
    unfold w
    rw [prod_ite_mem univ S (fun _ => Real.sqrt d * δ), univ_inter, prod_const, hS]
  exact not_le.mpr hbig (hvol.symm.le.trans (h.trans_eq he))

end Feasibility.Survivors
