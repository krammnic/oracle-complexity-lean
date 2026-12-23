import Feasibility.BlockReduction
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# A common regular tilt on lifted sheets

In local coordinates a stationary point of the tilted objective maps to the tilt
under the negative gradient of the original objective. Fixed-dimensional Sard
applies to that map. Second countability allows arbitrary local inverse charts,
even for sheets that are not globally graphs.
-/
noncomputable section
namespace Feasibility.BlockWitness
open Set MeasureTheory Filter Topology Function
open scoped RealInnerProductSpace

variable {X : Type*} [TopologicalSpace X] {m r d h p c : ℕ} {δ : ℝ}

/-- Negative Euclidean gradient in the free coordinates. -/
def tiltMap (g : Vec m → ℝ) (y : Vec m) : Vec m :=
  -(InnerProductSpace.toDual ℝ (Vec m)).symm (fderiv ℝ g y)

theorem tiltMap_inner (g : Vec m → ℝ) (y v : Vec m) :
    ⟪tiltMap g y,v⟫ = -(fderiv ℝ g y v) := by
  rw [tiltMap, inner_neg_left, InnerProductSpace.toDual_symm_apply]

theorem tiltMap_diff {g : Vec m → ℝ} {y : Vec m} (hg : ContDiffAt ℝ 2 g y) :
    DifferentiableAt ℝ (tiltMap g) y := by
  let e : NormedSpace.Dual ℝ (Vec m) ≃ₗᵢ[ℝ] Vec m :=
    (InnerProductSpace.toDual ℝ (Vec m)).symm
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) y := hg.fderiv_right (by norm_num)
  exact ((e.differentiable _).comp y (hd.differentiableAt le_rfl)).neg

theorem tiltMap_at_max {g : Vec m → ℝ} {y η : Vec m} (hg : ContDiffAt ℝ 2 g y)
    (hmax : IsLocalMax (fun z => g z + ⟪η,z⟫) y) :
    tiltMap g y = η := by
  have h := hmax.hasFDerivAt_eq_zero ((hg.differentiableAt (by norm_num)).hasFDerivAt.add
    (innerSL ℝ η).hasFDerivAt)
  have hh (v : Vec m) : ⟪tiltMap g y - η,v⟫ = 0 := by
    have hv : fderiv ℝ g y v + ⟪η,v⟫ = 0 :=
      congrArg (fun F : Vec m →L[ℝ] ℝ => F v) h
    rw [inner_sub_left, tiltMap_inner]
    linarith only [hv]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (hh _))

def criticalTilts (g : Vec m → ℝ) :=
  tiltMap g '' {y | ContDiffAt ℝ 2 g y ∧ (fderiv ℝ (tiltMap g) y).det = 0}

theorem criticalTilts_null (g : Vec m → ℝ) :
    volume (criticalTilts g) = 0 := by
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ (tiltMap g))
    volume (fun y hy => (tiltMap_diff hy.1).hasFDerivAt.hasFDerivWithinAt) (fun _ hy => hy.2)

namespace Sheet

variable (C : Sheet X m δ)

def ChartAt (j : Vec m → X) (x : X) : Prop :=
  j (C.u x) = x ∧
  (∀ᶠ y in 𝓝 (C.u x), j y ∈ C.D ∧ C.u (j y) = y) ∧
  ContinuousAt j (C.u x) ∧ ContDiffAt ℝ 2 (C.f ∘ j) (C.u x)

/-- A local inverse of the projection works throughout a relative neighborhood. -/
def Charted : Prop :=
  ∀ x ∈ C.D, ∃ j, ∀ᶠ y in 𝓝[C.D] x, C.ChartAt j y

def Regular (η : Vec m) (x : X) : Prop :=
  ∃ j, C.ChartAt j x ∧ tiltMap (C.f ∘ j) (C.u x) = η ∧
    Injective (fderiv ℝ (tiltMap (C.f ∘ j)) (C.u x))

def critical : Set (Vec m) :=
  {η | ∃ x ∈ C.D, IsMaxOn (C.objective η) C.D x ∧ ¬ C.Regular η x}

theorem stationary {x : X} {j : Vec m → X} {η : Vec m} (hj : C.ChartAt j x)
    (hmax : IsMaxOn (C.objective η) C.D x) :
    tiltMap (C.f ∘ j) (C.u x) = η := by
  refine tiltMap_at_max hj.2.2.2 ?_
  filter_upwards [hj.2.1] with y hy
  have h := isMaxOn_iff.mp hmax (j y) hy.1
  simpa only [objective,hy.2,comp_apply,hj.1] using h

theorem critical_null [SecondCountableTopology X] (hc : C.Charted) :
    volume C.critical = 0 := by
  classical
  letI : Nonempty X := ⟨C.trial⟩
  unfold Charted at hc
  choose! j hj using hc
  obtain ⟨t,_,ht,hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => {y | C.ChartAt (j x) y}) (s := C.D) hj
  haveI := ht.to_subtype
  have hnull : volume (⋃ a : t, criticalTilts (C.f ∘ j a.val)) = 0 :=
    measure_iUnion_null fun _ => criticalTilts_null _
  refine measure_mono_null ?_ hnull
  rintro η ⟨x,hx,hmax,hbad⟩
  obtain ⟨a,ha,hchart⟩ := mem_iUnion₂.mp (hcover hx)
  have he := C.stationary (j := j a) hchart hmax
  refine mem_iUnion.mpr ⟨⟨a,ha⟩, C.u x, ⟨hchart.2.2.2,?_⟩, he⟩
  by_contra hdet
  exact hbad ⟨j a,hchart,he,
    ((fderiv ℝ (tiltMap (C.f ∘ j a)) (C.u x)).toContinuousLinearEquivOfDetNeZero
      hdet).injective⟩

theorem regular_of_not_critical {η : Vec m} {x : X} (hη : η ∉ C.critical)
    (hx : x ∈ C.D) (hmax : IsMaxOn (C.objective η) C.D x) : C.Regular η x := by
  by_contra h
  exact hη ⟨x,hx,hmax,h⟩

end Sheet

variable [SecondCountableTopology X]

theorem charted_tilt (C : Fin r → Sheet X m δ) (hδ : 0 < δ)
    (hC : ∀ i, (C i).Charted) :
    ∃ (η : Vec m) (x : Fin r → X), ∀ i, (C i).Regular η (x i) ∧ x i ∈ (C i).D ∧
      IsMaxOn ((C i).objective η) (C i).D (x i) := by
  obtain ⟨η,x,hx⟩ := common_tilt volume C hδ (fun i => (C i).critical)
    (fun i => (C i).critical_null (hC i))
  exact ⟨η,x,fun i => ⟨(C i).regular_of_not_critical (hx i).1 (hx i).2.1 (hx i).2.2,(hx i).2⟩⟩

/-- Construct the trial input using local C² charts and a lift at regular
stationary maxima. No exceptional set, measure or genericity certificate
is requested. -/
def TrialLift.ofCharts {Z : ZeroFamily d r h p c} {T : Mat d} {B : Fin r → Vec d}
    (C : Fin r → Sheet X r δ) (hC : ∀ i, (C i).Charted) (a : Fin r → X → Vec d)
    (htrial : ∀ i, ‖a i (C i).trial + T (B i)‖ ≤ δ)
    (ha : ∀ i x, x ∈ (C i).D →
      ‖a i x - a i (C i).trial‖ ≤ ‖(C i).u x - (C i).u (C i).trial‖)
    (lift : ∀ (η : Vec r) (x : Fin r → X),
      (∀ i, (C i).Regular η (x i) ∧ x i ∈ (C i).D ∧
        IsMaxOn ((C i).objective η) (C i).D (x i)) →
      ∀ U : Mat d, (∀ i, U (B i) = -a i (x i)) → Nonempty (LiftedZero Z U B)) :
    TrialLift X Z T B δ where
  sheets := C
  γ := volume
  positive := inferInstance
  critical i := (C i).critical
  null i := (C i).critical_null (hC i)
  a := a
  error := htrial
  displacement := ha
  lift η x hx := lift η x (fun i =>
    ⟨(C i).regular_of_not_critical (hx i).1 (hx i).2.1 (hx i).2.2,(hx i).2⟩)

end Feasibility.BlockWitness
