import Feasibility.BlockWitness
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Compact

/-!
# From failed replay to simultaneous trial witnesses (Appendix E)

The argument uses density of realizable paths on a connected sheet.
A compact superlevel and a null set of bad tilts for each sheet suffice
to choose maximizers for all trials with a *single* tilt. This file
does not assume any Sard theorem as an axiom. Nullity of the critical
values must be supplied separately.
-/

noncomputable section
namespace Feasibility.BlockWitness
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {X : Type*} [TopologicalSpace X] {d m r : ℕ} {δ : ℝ}

/-- A positive superlevel is compact if the function is nonpositive
on the finite boundary and the superlevel is bounded by a compact set.
The values outside the closure of the sheet do not matter. -/
theorem compact_level {D K : Set X} {f : X → ℝ} {a : ℝ}
    (hf : Continuous f) (ha : 0 < a)
    (hboundary : ∀ x ∈ closure D, x ∉ D → f x ≤ 0)
    (hK : IsCompact K) (hbound : ∀ x ∈ D, a ≤ f x → x ∈ K) :
    IsCompact {x ∈ D | a ≤ f x} := by
  have he : {x ∈ D | a ≤ f x} = K ∩ (closure D ∩ {x | a ≤ f x}) := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨hbound x hx hx', subset_closure hx, hx'⟩
    · rintro ⟨_, hx, hx'⟩
      exact ⟨by_contra fun hn => not_le_of_gt (ha.trans_le hx') (hboundary _ hx hn), hx'⟩
  rw [he]
  exact hK.inter_right (isClosed_closure.inter (isClosed_le continuous_const hf))

/-- A lifted connected component, its realizable points, and the trial.
The replay hypothesis rules out the open annulus only on the dense set
of realizable paths. -/
structure Sheet (X : Type*) [TopologicalSpace X] (m : ℕ) (δ : ℝ) where
  D : Set X
  trial : X
  mem : trial ∈ D
  connected : IsPreconnected D
  u : X → Vec m
  projection : Continuous u
  paths : Set X
  dense : D ⊆ closure paths
  noReplay : ∀ x ∈ paths, ¬ (δ / 2 < ‖u x - u trial‖ ∧ ‖u x - u trial‖ < δ)
  f : X → ℝ
  positive : 0 < f trial
  cont : ContinuousOn f D
  compact : IsCompact {x ∈ D | f trial / 2 ≤ f x}

/-- (det:small) follows by hitting the intermediate radius 3δ/4
and then using density inside the open annulus. -/
theorem Sheet.small (C : Sheet X m δ) (hδ : 0 < δ) (x : X) (hx : x ∈ C.D) :
    ‖C.u x - C.u C.trial‖ < δ := by
  let g (y : X) := ‖C.u y - C.u C.trial‖
  have hg : Continuous g := (C.projection.sub continuous_const).norm
  by_contra! h
  have hmid : 3 * δ / 4 ∈ Icc (g C.trial) (g x) := by
    have ht : g C.trial = 0 := by simp [g]
    change δ ≤ g x at h
    constructor <;> linarith
  obtain ⟨y, hy, he⟩ := C.connected.intermediate_value C.mem hx hg.continuousOn hmid
  have hopen : IsOpen (g ⁻¹' Ioo (δ / 2) δ) := isOpen_Ioo.preimage hg
  have hy' : y ∈ g ⁻¹' Ioo (δ / 2) δ := by
    change δ / 2 < g y ∧ g y < δ
    constructor <;> linarith
  obtain ⟨z, hz, hpath⟩ := mem_closure_iff_nhds.mp (C.dense hy) _ (hopen.mem_nhds hy')
  exact C.noReplay z hpath hz

def Sheet.objective (C : Sheet X m δ) (η : Vec m) (x : X) :=
  C.f x + ⟪η, C.u x⟫

/-- A sufficiently small tilt still attains its global maximum on D. -/
theorem Sheet.maximizer (C : Sheet X m δ) (hδ : 0 < δ) {η : Vec m}
    (hη : ‖η‖ * δ < C.f C.trial / 2) :
    ∃ x ∈ C.D, IsMaxOn (C.objective η) C.D x := by
  let K := {x ∈ C.D | C.f C.trial / 2 ≤ C.f x}
  have ht : C.trial ∈ K := ⟨C.mem, by linarith [C.positive]⟩
  have hcont : ContinuousOn (C.objective η) K :=
    (C.cont.mono (show K ⊆ C.D from fun _ h => h.1)).add
      ((continuous_const.inner C.projection).continuousOn)
  obtain ⟨x, hx, hmax⟩ := C.compact.exists_isMaxOn ⟨C.trial, ht⟩ hcont
  refine ⟨x, hx.1, isMaxOn_iff.mpr fun y hy => ?_⟩
  by_cases hfy : C.f C.trial / 2 ≤ C.f y
  · exact hmax ⟨hy, hfy⟩
  apply le_trans _ (hmax ht)
  have hlin := (real_inner_le_norm η (C.u y - C.u C.trial)).trans
    (mul_le_mul_of_nonneg_left (C.small hδ y hy).le (norm_nonneg _))
  rw [inner_sub_right] at hlin
  unfold Sheet.objective
  linarith

/-- The finite intersection of admissible tilt neighborhoods contains
zero. Removing finitely many null critical-value sets leaves a common
tilt admitting regular maximizers in every copy. -/
theorem common_tilt [MeasurableSpace (Vec m)] (γ : Measure (Vec m))
    [Measure.IsOpenPosMeasure γ] (C : Fin r → Sheet X m δ) (hδ : 0 < δ)
    (critical : Fin r → Set (Vec m)) (hnull : ∀ i, γ (critical i) = 0) :
    ∃ (η : Vec m) (x : Fin r → X), ∀ i, η ∉ critical i ∧ x i ∈ (C i).D ∧
      IsMaxOn ((C i).objective η) (C i).D (x i) := by
  let W (i : Fin r) := {η : Vec m | ‖η‖ * δ < (C i).f (C i).trial / 2}
  have hopen : IsOpen (⋂ i, W i) := isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_norm.mul continuous_const) continuous_const
  have hzero : (0 : Vec m) ∈ ⋂ i, W i := mem_iInter.mpr fun i => by
    simpa [W] using half_pos (C i).positive
  have havoid : ¬ (⋂ i, W i) ⊆ ⋃ i, critical i := by
    intro hsub
    exact hopen.measure_ne_zero γ ⟨0, hzero⟩
      (measure_mono_null hsub (measure_iUnion_null hnull))
  obtain ⟨η, hη, hreg⟩ := not_subset.mp havoid
  choose x hx hmax using fun i => (C i).maximizer hδ (mem_iInter.mp hη i)
  exact ⟨η, x, fun i => ⟨fun hi => hreg (mem_iUnion.mpr ⟨i, hi⟩), hx i, hmax i⟩⟩

/-- A lift back to the original coordinates preserving the complementary
component gives the residual bound required by `near` and `Estimates.trial`.
This uses one shared tilt, even if the sheets have different heights. -/
theorem trial_witness [MeasurableSpace (Vec m)] (γ : Measure (Vec m))
    [Measure.IsOpenPosMeasure γ] (C : Fin r → Sheet X m δ) (hδ : 0 < δ)
    (critical : Fin r → Set (Vec m)) (hnull : ∀ i, γ (critical i) = 0)
    (T : Mat d) (b : Fin r → Vec d) (a : Fin r → X → Vec d)
    (htrial : ∀ i, ‖a i (C i).trial + T (b i)‖ ≤ δ)
    (hlift : ∀ i x, x ∈ (C i).D →
      ‖a i x - a i (C i).trial‖ ≤ ‖(C i).u x - (C i).u (C i).trial‖) :
    ∃ (η : Vec m) (x : Fin r → X), ∀ i,
      (η ∉ critical i ∧ x i ∈ (C i).D ∧ IsMaxOn ((C i).objective η) (C i).D (x i)) ∧
      ‖a i (x i) + T (b i)‖ ≤ 2 * δ := by
  obtain ⟨η, x, hx⟩ := common_tilt γ C hδ critical hnull
  refine ⟨η, x, fun i => ⟨hx i, ?_⟩⟩
  have hm := (hx i).2.1
  have he := (hlift i _ hm).trans ((C i).small hδ _ hm).le
  calc
    _ = ‖(a i (x i) - a i (C i).trial) + (a i (C i).trial + T (b i))‖ := by
      rw [← add_assoc, sub_add_cancel]
    _ ≤ δ + δ := (norm_add_le _ _).trans (add_le_add he (htrial i))
    _ = _ := (two_mul _).symm

end Feasibility.BlockWitness
