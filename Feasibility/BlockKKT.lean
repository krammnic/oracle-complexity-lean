import Feasibility.BlockHessian

/-!
# The square primal and multiplier system

Differentiate the actual stationarity and constraint equations. The free
coordinate Hessian obtained by excluding critical tilts controls the
kernel of this differential. No invertibility or Lagrange multiplier
assumption is needed at the maximum.
-/
noncomputable section
namespace Feasibility.BlockWitness
open Set Filter Topology Function
open scoped RealInnerProductSpace
variable {d r h p c m : ℕ} {δ : ℝ}

namespace Sheet.Level
variable {C : Sheet (Vec p) m δ} (L : Level C c) {x : Vec p} {η : Vec m}

def kkt (η : Vec m) (z : LocalPair p c) : LocalPair p c :=
  (riesz p (fderiv ℝ (L.lagrangian η z.2) z.1),L.G z.1)

def adjoint (x : Vec p) : Vec c →ₗ[ℝ] Vec p where
  toFun l := riesz p ((innerSL ℝ l).comp (fderiv ℝ L.G x))
  map_add' := by
    intro x y
    rw [map_add,ContinuousLinearMap.add_comp,map_add]
  map_smul' := by
    intro a x
    simp

theorem adjoint_rule (x : Vec p) (l : Vec c) (v : Vec p) :
    ⟪L.adjoint x l,v⟫ = ⟪l,fderiv ℝ L.G x v⟫ := riesz_apply _ _

theorem derivative_shift (hx : x ∈ C.D) (η : Vec m) (l : Vec c) :
    ∀ᶠ y in 𝓝 x, ∀ a : Vec c, fderiv ℝ (L.lagrangian η a) y =
      fderiv ℝ (L.lagrangian η l) y + (innerSL ℝ (a - l)).comp (fderiv ℝ L.G y) := by
  filter_upwards [(L.smooth_objective hx η).eventually (by norm_num),
    (L.equations x hx).eventually (by norm_num)] with y ho hg
  have he (a : Vec c) : fderiv ℝ (L.lagrangian η a) y =
      fderiv ℝ (C.objective η) y + (innerSL ℝ a).comp (fderiv ℝ L.G y) :=
    ((ho.differentiableAt (by norm_num)).hasFDerivAt.add
      ((innerSL ℝ a).hasFDerivAt.comp y
        (hg.differentiableAt (by norm_num)).hasFDerivAt)).fderiv
  intro a
  rw [he,he,map_sub,ContinuousLinearMap.sub_comp]
  abel

theorem kkt_derivative (hx : x ∈ C.D) (η : Vec m) (l : Vec c) :
    DifferentiableAt ℝ (L.kkt η) (x,l) ∧
      ∀ v a, fderiv ℝ (L.kkt η) (x,l) (v,a) =
        (L.hessian x η l v + L.adjoint x a,fderiv ℝ L.G x v) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (L.lagrangian η l)) x :=
    (L.smooth_lagrangian hx η l).fderiv_right (by norm_num)
  have hg : ContDiffAt ℝ 1 (fderiv ℝ L.G) x :=
    (L.equations x hx).fderiv_right (by norm_num)
  have h₁ := (hd.differentiableAt le_rfl).hasFDerivAt.comp (f := Prod.fst) (x,l) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,l)))
  have h₂ := (hg.differentiableAt le_rfl).hasFDerivAt.comp (f := Prod.fst) (x,l) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,l)))
  have h₃ := (innerSL ℝ : Vec c →L[ℝ] Vec c →L[ℝ] ℝ).hasFDerivAt.comp (x,l) ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x,l))).sub_const l)
  have h₄ := h₁.add (h₃.clm_comp h₂)
  have h₅ := (riesz p).toContinuousLinearMap.hasFDerivAt.comp (x,l) h₄
  have h₆ := ((L.equations x hx).differentiableAt (by norm_num)).hasFDerivAt.comp (f := Prod.fst)
    (x,l) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,l)))
  have H := (h₅.prodMk h₆).congr_of_eventuallyEq (f₁ := L.kkt η) (by
    filter_upwards [(continuous_fst.continuousAt (x := (x,l))).tendsto.eventually
      (L.derivative_shift hx η l)] with z hz
    simp only [kkt, comp_apply, hz z.2]
    rfl)
  refine ⟨H.differentiableAt, fun v a => ?_⟩
  rw [H.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, comp_apply, sub_self, map_zero,
    ContinuousLinearMap.zero_comp, zero_add, map_add]
  rfl

def jac (x : Vec p) (η : Vec m) (l : Vec c) :=
  (fderiv ℝ (L.kkt η) (x,l)).toLinearMap

theorem regular_max {η : Vec m} (hx : x ∈ C.D) (hreg : C.Regular η x)
    (hmax : IsMaxOn (C.objective η) C.D x) :
    ∃ l : Vec c, L.kkt η (x,l) = 0 ∧
      HasFDerivAt (L.kkt η) (fderiv ℝ (L.kkt η) (x,l)) (x,l) ∧
      Bijective (L.jac x η l) := by
  obtain ⟨j,hj,_,hi⟩ := hreg
  obtain ⟨l,hl⟩ := L.multiplier hx hj hmax
  obtain ⟨hd,hpair⟩ := L.kkt_derivative hx η l
  refine ⟨l,?_,hd.hasFDerivAt,?_⟩
  · simp [kkt,hl,(L.feasible hx).2]
  · exact lagrange_bijective (fderiv ℝ L.G x).toLinearMap (L.adjoint x) (L.hessian x η l)
      (L.jac x η l) hpair (L.adjoint_rule x) (L.rows hx) (L.nondegenerate hx hj hi hl)

theorem common_kkt (S : Fin r → Sheet (Vec p) m δ) (F : ∀ i, (S i).Level c)
    (hδ : 0 < δ) :
    ∃ (η : Vec m) (y : Fin r → Vec p) (l : Fin r → Vec c), ∀ i,
      y i ∈ (S i).D ∧ IsMaxOn ((S i).objective η) (S i).D (y i) ∧
      (F i).kkt η (y i,l i) = 0 ∧
      HasFDerivAt ((F i).kkt η) (fderiv ℝ ((F i).kkt η) (y i,l i)) (y i,l i) ∧
      Bijective ((F i).jac (y i) η (l i)) := by
  obtain ⟨η,y,hy⟩ := charted_tilt S hδ (fun i => (F i).charted)
  choose l hl using fun i => (F i).regular_max (hy i).2.1 (hy i).1 (hy i).2.2
  exact ⟨η,y,l,fun i => ⟨(hy i).2.1,(hy i).2.2,hl i⟩⟩

end Sheet.Level
end Feasibility.BlockWitness
