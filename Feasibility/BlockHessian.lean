import Feasibility.BlockCharts

/-!
# Lagrange multipliers and Hessians on a regular component

The differential of a chart identifies the free coordinates with the kernel
of the equation differential. Stationarity in the chart therefore gives
a multiplier. At a stationary point the second derivative of the chart
drops out of the chain rule. This transfers regularity of the tilt to
nondegeneracy of the constrained Hessian.
-/
noncomputable section
namespace Feasibility.BlockWitness
open Set MeasureTheory Filter Topology Function
open scoped RealInnerProductSpace
variable {m p c : ℕ} {δ : ℝ}

/-- The second derivative of a pullback at an ambient critical point. -/
theorem second_pullback {F : Vec p → ℝ} {j : Vec m → Vec p} {z : Vec m}
    (hf : ContDiffAt ℝ 2 F (j z)) (hj : ContDiffAt ℝ 2 j z)
    (hzero : fderiv ℝ F (j z) = 0) (u v : Vec m) :
    fderiv ℝ (fderiv ℝ (F ∘ j)) z u v =
      fderiv ℝ (fderiv ℝ F) (j z) (fderiv ℝ j z u) (fderiv ℝ j z v) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) (j z) := hf.fderiv_right (by norm_num)
  have hk : ContDiffAt ℝ 1 (fderiv ℝ j) z := hj.fderiv_right (by norm_num)
  have hc := ((hd.differentiableAt le_rfl).hasFDerivAt.comp z
    (hj.differentiableAt (by norm_num)).hasFDerivAt).clm_comp (hk.differentiableAt le_rfl).hasFDerivAt
  have he : fderiv ℝ (F ∘ j) =ᶠ[𝓝 z] fun y =>
      (fderiv ℝ F (j y)).comp (fderiv ℝ j y) := by
    filter_upwards [hj.continuousAt.tendsto.eventually (hf.eventually (by norm_num)),
      hj.eventually (by norm_num)] with y hy hz
    exact fderiv_comp y (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  rw [(hc.congr_of_eventuallyEq he).fderiv]
  simp only [comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, hzero,
    ContinuousLinearMap.zero_apply, zero_add]

/-- The linear part of an objective has zero second derivative. -/
theorem second_linear {g : Vec m → ℝ} {z : Vec m}
    (hg : ContDiffAt ℝ 2 g z) (η : Vec m) :
    fderiv ℝ (fderiv ℝ (fun y => g y + ⟪η,y⟫)) z =
      fderiv ℝ (fderiv ℝ g) z := by
  have he : fderiv ℝ (fun y => g y + ⟪η,y⟫) =ᶠ[𝓝 z] fun y =>
      fderiv ℝ g y + innerSL ℝ η := by
    filter_upwards [hg.eventually (by norm_num)] with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.add (innerSL ℝ η).hasFDerivAt).fderiv
  rw [he.fderiv_eq,fderiv_add_const]

def riesz (m : ℕ) : (Vec m →L[ℝ] ℝ) ≃L[ℝ] Vec m :=
  (InnerProductSpace.toDual ℝ (Vec m)).symm.toContinuousLinearEquiv

theorem riesz_apply (f : Vec m →L[ℝ] ℝ) (v : Vec m) : ⟪riesz m f,v⟫ = f v :=
  InnerProductSpace.toDual_symm_apply

theorem second_injective {g : Vec m → ℝ} {z : Vec m}
    (hg : ContDiffAt ℝ 2 g z) (hinj : Injective (fderiv ℝ (tiltMap g) z))
    {v : Vec m} (hv : ∀ u, fderiv ℝ (fderiv ℝ g) z v u = 0) : v = 0 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) z := hg.fderiv_right (by norm_num)
  have ht := (((riesz m).toContinuousLinearMap.hasFDerivAt).comp z
    (hd.differentiableAt le_rfl).hasFDerivAt).neg
  have he : fderiv ℝ (fderiv ℝ g) z v = 0 := ContinuousLinearMap.ext hv
  apply hinj
  rw [map_zero]
  change fderiv ℝ (fun x => -((riesz m).toContinuousLinearMap ∘ fderiv ℝ g) x) z v = 0
  rw [ht.fderiv]
  simp [he]

namespace Sheet.Level

variable {C : Sheet (Vec p) m δ} (L : Level C c) {x : Vec p} {η : Vec m} {j : Vec m → Vec p}

theorem rank_pair (hx : x ∈ C.D) :
    Bijective ((fderiv ℝ C.u x).prod (fderiv ℝ L.G x)) := by
  have he := (((L.projection x hx).differentiableAt (by norm_num)).hasFDerivAt.prodMk
    ((L.equations x hx).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [← he]
  exact L.rank x hx

theorem rows (hx : x ∈ C.D) : Surjective (fderiv ℝ L.G x) := by
  intro w
  obtain ⟨y,hy⟩ := (L.rank_pair hx).2 (0,w)
  exact ⟨y,congrArg Prod.snd hy⟩

theorem tangent (hx : x ∈ C.D) (hj : C.ChartAt j x) (u : Vec m) :
    fderiv ℝ C.u x (fderiv ℝ j (C.u x) u) = u ∧
    fderiv ℝ L.G x (fderiv ℝ j (C.u x) u) = 0 := by
  have hd := ((L.smooth_chart hx hj).differentiableAt (by norm_num)).hasFDerivAt
  have hu : HasFDerivAt C.u (fderiv ℝ C.u x) (j (C.u x)) := by
    rw [hj.1]; exact ((L.projection x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hg : HasFDerivAt L.G (fderiv ℝ L.G x) (j (C.u x)) := by
    rw [hj.1]; exact ((L.equations x hx).differentiableAt (by norm_num)).hasFDerivAt
  have he : C.u ∘ j =ᶠ[𝓝 (C.u x)] id := hj.2.1.mono fun _ h => h.2
  have hz : L.G ∘ j =ᶠ[𝓝 (C.u x)] fun _ => 0 :=
    hj.2.1.mono fun _ h => (L.feasible h.1).2
  have a := (hu.comp _ hd).unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)
  have b := (hg.comp _ hd).unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hz)
  exact ⟨congrArg (fun F : Vec m →L[ℝ] Vec m => F u) a,
    congrArg (fun F : Vec m →L[ℝ] Vec c => F u) b⟩

theorem tangent_inverse (hx : x ∈ C.D) (hj : C.ChartAt j x) {v : Vec p}
    (hv : fderiv ℝ L.G x v = 0) :
    fderiv ℝ j (C.u x) (fderiv ℝ C.u x v) = v := by
  apply (L.rank_pair hx).1
  obtain ⟨h₁,h₂⟩ := L.tangent hx hj (fderiv ℝ C.u x v)
  exact Prod.ext h₁ (h₂.trans hv.symm)

include L in
theorem smooth_objective (hx : x ∈ C.D) (η : Vec m) : ContDiffAt ℝ 2 (C.objective η) x :=
  (L.smooth x hx).add ((innerSL ℝ η).contDiff.contDiffAt.comp x (L.projection x hx))

def lagrangian (η : Vec m) (l : Vec c) (y : Vec p) := C.objective η y + ⟪l,L.G y⟫

theorem smooth_lagrangian (hx : x ∈ C.D) (η : Vec m) (l : Vec c) :
    ContDiffAt ℝ 2 (L.lagrangian η l) x :=
  (L.smooth_objective hx η).add
    ((innerSL ℝ l).contDiff.contDiffAt.comp x (L.equations x hx))

theorem derivative (hx : x ∈ C.D) (η : Vec m) (l : Vec c) :
    fderiv ℝ (L.lagrangian η l) x =
    fderiv ℝ (C.objective η) x + (innerSL ℝ l).comp (fderiv ℝ L.G x) :=
  (((L.smooth_objective hx η).differentiableAt (by norm_num)).hasFDerivAt.add
    ((innerSL ℝ l).hasFDerivAt.comp x
      ((L.equations x hx).differentiableAt (by norm_num)).hasFDerivAt)).fderiv

theorem multiplier (hx : x ∈ C.D) (hj : C.ChartAt j x)
    (hmax : IsMaxOn (C.objective η) C.D x) :
    ∃ l : Vec c, fderiv ℝ (L.lagrangian η l) x = 0 := by
  let A := fderiv ℝ L.G x
  let F := fderiv ℝ (C.objective η) x
  have hloc : IsLocalMax (C.objective η ∘ j) (C.u x) := by
    filter_upwards [hj.2.1] with z hz
    simpa only [comp_apply,hj.1] using isMaxOn_iff.mp hmax _ hz.1
  have hF : HasFDerivAt (C.objective η) F (j (C.u x)) := by
    rw [hj.1]
    exact ((L.smooth_objective hx η).differentiableAt (by norm_num)).hasFDerivAt
  have hd := hloc.hasFDerivAt_eq_zero (hF.comp _
    ((L.smooth_chart hx hj).differentiableAt (by norm_num)).hasFDerivAt)
  have hz (v : Vec p) (hv : A v = 0) : F v = 0 := by
    have hs : F (fderiv ℝ j (C.u x) (fderiv ℝ C.u x v)) = 0 :=
      congrArg (fun T : Vec m →L[ℝ] ℝ => T (fderiv ℝ C.u x v)) hd
    rwa [L.tangent_inverse hx hj hv] at hs
  obtain ⟨b,hb⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (L.rows hx))
  let l := riesz c (-(F.comp b.toContinuousLinearMap))
  refine ⟨l,?_⟩
  rw [L.derivative hx]
  apply ContinuousLinearMap.ext
  intro v
  change F v + ⟪l,A v⟫ = 0
  have hright : A (b (A v)) = A v := LinearMap.congr_fun hb (A v)
  have h := hz (v - b (A v)) (by rw [map_sub,hright,sub_self])
  rw [map_sub] at h
  rw [show ⟪l,A v⟫ = -F (b (A v)) from riesz_apply _ _]
  exact h

def hessian (x : Vec p) (η : Vec m) (l : Vec c) : Mat p :=
  (riesz p).toLinearEquiv.toLinearMap.comp
    (fderiv ℝ (fderiv ℝ (L.lagrangian η l)) x).toLinearMap

theorem nondegenerate (hx : x ∈ C.D) (hj : C.ChartAt j x)
    (hinj : Injective (fderiv ℝ (tiltMap (C.f ∘ j)) (C.u x)))
    {l : Vec c} (hl : fderiv ℝ (L.lagrangian η l) x = 0)
    (y : Vec p) (hy : fderiv ℝ L.G x y = 0)
    (hker : ∀ v, fderiv ℝ L.G x v = 0 → ⟪L.hessian x η l y,v⟫ = 0) : y = 0 := by
  have he : L.lagrangian η l ∘ j =ᶠ[𝓝 (C.u x)] fun z => (C.f ∘ j) z + ⟪η,z⟫ := by
    filter_upwards [hj.2.1] with z hz
    simp only [comp_apply,lagrangian,objective,hz.2,(L.feasible hz.1).2,inner_zero_right, add_zero]
  have hf : ContDiffAt ℝ 2 (L.lagrangian η l) (j (C.u x)) := by
    rw [hj.1]; exact L.smooth_lagrangian hx η l
  have hzero : fderiv ℝ (L.lagrangian η l) (j (C.u x)) = 0 := by rwa [hj.1]
  have hu : fderiv ℝ C.u x y = 0 := by
    apply second_injective hj.2.2.2 hinj
    intro v
    have h := second_pullback hf (L.smooth_chart hx hj) hzero (fderiv ℝ C.u x y) v
    rw [he.fderiv.fderiv_eq, second_linear hj.2.2.2, hj.1, L.tangent_inverse hx hj hy] at h
    have hz := hker _ (L.tangent hx hj v).2
    rw [h]
    exact (riesz_apply _ _).symm.trans hz
  have hs := L.tangent_inverse hx hj hy
  rw [hu,map_zero] at hs
  exact hs.symm

end Sheet.Level
end Feasibility.BlockWitness
