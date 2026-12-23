import Feasibility.SimulationLift
/-! # The lift with curvature (L+μ)/2 and scalar derivative variation (L−μ)/2 -/
noncomputable section
namespace Feasibility.Near
open Screening.Cubes Bump
open scoped RealInnerProductSpace
variable {n : ℕ} {μ L c : ℝ} {F G : ℝ → ℝ}

def val (μ L : ℝ) (i : Fin n) (F : ℝ → ℝ) (x : V n) := ((L+μ)/4)*‖x‖^2 + F (x i)
def grad (μ L : ℝ) (i : Fin n) (G : ℝ → ℝ) (x : V n) :=
  ((L+μ)/2) • x + EuclideanSpace.single i (G (x i))

theorem lift_support (i : Fin n) (hl : μ < L)
    (hd : ∀ x, HasDerivAt F (G x) x) (hg : ∀ x y, |G x - G y| ≤ (L-μ)/2 * |x-y|)
    (x y : V n) :
    val μ L i F x + ⟪grad μ L i G x,y-x⟫ + μ/2*‖y-x‖^2 ≤ val μ L i F y := by
  have he := (abs_le.mp (scalar_error hd hg (x i) (y i))).1
  have hu := pow_le_pow_left₀ (abs_nonneg _) (coordinate_distance i y x) 2
  rw [sq_abs] at hu
  have hc := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hl.le)
  rw [norm_sub_sq_real,real_inner_comm x y] at hc
  rw [val,val,grad,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left,
    starRingEnd_apply,star_trivial,PiLp.sub_apply,norm_sub_sq_real,real_inner_comm x y,inner_sub_right,
    real_inner_self_eq_norm_sq]
  linarith only [hc,he]

theorem lift_gradient (i : Fin n) (hm : 0 < μ) (hl : μ < L)
    (hg : ∀ x y, |G x - G y| ≤ (L-μ)/2 * |x-y|) (x z : V n) :
    ‖grad μ L i G x - grad μ L i G z‖ ≤ L*‖x-z‖ := by
  have hL := hm.trans hl
  have hgap := sub_pos.mpr hl
  rw [grad,grad,add_sub_add_comm,← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (L+μ)/2),
    ← dist_eq_norm (EuclideanSpace.single i (G (x i))) _,EuclideanSpace.dist_single_same,Real.dist_eq]
  have hh := (hg (x i) (z i)).trans
    (mul_le_mul_of_nonneg_left (coordinate_distance i x z) (by positivity))
  linarith only [hh]

theorem lift (i : Fin n) (hm : 0 < μ) (hl : μ < L) (hd : ∀ x, HasDerivAt F (G x) x)
    (hg : ∀ x y, |G x - G y| ≤ (L-μ)/2 * |x-y|) (hc : G c = -((L+μ)/2) * c) :
    let f := val μ L i F
    let g := grad μ L i G
    let y := EuclideanSpace.single i c
    (∀ x, μ/2 * (x i - c)^2 ≤ f x - f y) ∧ ConvexOn ℝ Set.univ (fun x => f x - μ/2*‖x‖^2) ∧
    (∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ (∀ x z, ‖g x - g z‖ ≤ L*‖x-z‖) := by
  intro f g y
  have hsupport (x z) := lift_support i hl hd hg x z
  have hgrad (x z) := lift_gradient i hm hl hg x z
  refine ⟨?_,?_,?_,hgrad⟩
  · intro x
    have hc' : y i = c := by simp [y,EuclideanSpace.single_apply]
    have hzero : grad μ L i G y = 0 := by
      rw [grad,hc',hc]
      ext j
      by_cases hj : i = j
      · subst j
        simp [y,EuclideanSpace.single_apply]
      · simp [y,EuclideanSpace.single_apply,hj,Ne.symm hj]
    have hs := hsupport y x
    rw [hzero,inner_zero_left,add_zero] at hs
    have hx := pow_le_pow_left₀ (abs_nonneg _) (coordinate_distance i x y) 2
    rw [hc',sq_abs] at hx
    unfold f
    linarith only [hs,mul_le_mul_of_nonneg_left hx hm.le]
  · let ψ (x : V n) := f x - μ/2*‖x‖^2
    have hs (x z : V n) : ψ x + ⟪g x - μ • x,z-x⟫ ≤ ψ z := by
      have hh := hsupport x z
      rw [norm_sub_sq_real,real_inner_comm x z] at hh
      unfold ψ f g
      rw [inner_sub_left,real_inner_smul_left,inner_sub_right x z x,
        real_inner_self_eq_norm_sq]
      linarith only [hh]
    refine ⟨convex_univ,?_⟩
    intro x _ z _ a b ha hb hab
    let v := a • x + b • z
    have hzero : a * ⟪g v - μ • v,x-v⟫ + b * ⟪g v - μ • v,z-v⟫ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
        smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul,
        show a • x + b • z = v from rfl, sub_self, inner_zero_right]
    change ψ v ≤ a * ψ x + b * ψ z
    linarith only [mul_le_mul_of_nonneg_left (hs v x) ha,
      mul_le_mul_of_nonneg_left (hs v z) hb,hzero,congrArg (fun r : ℝ => r*ψ v) hab]
  · intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    have hp : 0 < L := by linarith
    refine ⟨ε/L,by positivity,?_⟩
    intro z hz
    rw [dist_zero_right,lt_div_iff₀ hp] at hz
    change ‖f (x+z) - f x - ⟪g x,z⟫‖ ≤ ε*‖z‖
    have hs (a b : V n) : f a + ⟪g a,b-a⟫ ≤ f b :=
      le_trans (le_add_of_nonneg_right (by positivity)) (hsupport a b)
    have hlo := hs x (x+z)
    have hhi := hs (x+z) x
    rw [add_sub_cancel_left] at hlo
    rw [show x-(x+z) = -z by abel,inner_neg_right] at hhi
    have hb := hgrad (x+z) x
    rw [add_sub_cancel_left] at hb
    have hb' : ‖g (x+z)-g x‖ ≤ ε := hb.trans (by linarith)
    have ht := (real_inner_le_norm (g (x+z)-g x) z).trans
      (mul_le_mul_of_nonneg_right hb' (norm_nonneg z))
    rw [inner_sub_left] at ht
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith only [ht,hhi]

end Feasibility.Near
