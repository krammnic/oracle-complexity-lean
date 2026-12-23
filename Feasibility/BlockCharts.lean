import Feasibility.BlockSard
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local coordinates on a guarded regular component

Augment the defining equations by the free coordinate projection. The
inverse function theorem gives a local inverse of this square map. Its
restriction to zero in the equation coordinates stays on the original
component by connectedness of small balls.
-/
noncomputable section
namespace Feasibility.BlockWitness
open Set MeasureTheory Filter Topology Function Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {m r p c : ℕ} {δ : ℝ}

namespace Sheet

/-- The open set W may encode all strict guards. At each point of the
component the equations together with the projection have invertible derivative. -/
structure Level (C : Sheet X m δ) (c : ℕ) where
  W : Set X
  G : X → Vec c
  guards : IsOpen W
  component : C.D = connectedComponentIn {x ∈ W | G x = 0} C.trial
  projection : ∀ x ∈ C.D, ContDiffAt ℝ 2 C.u x
  equations : ∀ x ∈ C.D, ContDiffAt ℝ 2 G x
  smooth : ∀ x ∈ C.D, ContDiffAt ℝ 2 C.f x
  rank : ∀ x ∈ C.D, Bijective (fderiv ℝ (fun y => (C.u y,G y)) x)

namespace Level
variable {C : Sheet X m δ} (L : Level C c)

omit [FiniteDimensional ℝ X] in
theorem feasible {x : X} (hx : x ∈ C.D) : x ∈ L.W ∧ L.G x = 0 := by
  rw [L.component] at hx
  exact connectedComponentIn_subset {y ∈ L.W | L.G y = 0} C.trial hx

omit [FiniteDimensional ℝ X] in
theorem component_at {x : X} (hx : x ∈ C.D) :
    C.D = connectedComponentIn {y ∈ L.W | L.G y = 0} x := by
  rw [L.component] at hx ⊢
  exact connectedComponentIn_eq hx

omit [FiniteDimensional ℝ X] in
theorem connected_inverse {x : X} (hx : x ∈ C.D) {j : Vec m → X}
    (he : j (C.u x) = x) (hc : ContDiffAt ℝ 2 j (C.u x))
    (hi : ∀ᶠ y in 𝓝 (C.u x), (C.u (j y),L.G (j y)) = (y,0)) :
    ∀ᶠ y in 𝓝 (C.u x), j y ∈ C.D ∧ C.u (j y) = y := by
  have hw : ∀ᶠ y in 𝓝 (C.u x), j y ∈ L.W :=
    hc.continuousAt.preimage_mem_nhds (L.guards.mem_nhds (by rw [he]; exact (L.feasible hx).1))
  obtain ⟨ε,hε,hall⟩ := Metric.eventually_nhds_iff.mp
    ((hi.and hw).and (hc.eventually (by norm_num)))
  let B := ball (C.u x) ε
  have him : j '' B ⊆ {y ∈ L.W | L.G y = 0} := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨(hall hy).1.2,congrArg Prod.snd (hall hy).1.1⟩
  have hcon : IsPreconnected (j '' B) :=
    (convex_ball (C.u x) ε).isPreconnected.image j
      (fun y hy => (hall hy).2.continuousAt.continuousWithinAt)
  have hmem : x ∈ j '' B := ⟨_,mem_ball_self hε,he⟩
  have hs : j '' B ⊆ C.D := by
    rw [L.component_at hx]
    exact hcon.subset_connectedComponentIn hmem him
  filter_upwards [ball_mem_nhds (C.u x) hε, hi] with y hy hi'
  exact ⟨hs ⟨y,hy,rfl⟩,congrArg Prod.fst hi'⟩

include L in
theorem coordinates {x : X} (hx : x ∈ C.D) :
    ∃ j : Vec m → X, j (C.u x) = x ∧ ContDiffAt ℝ 2 j (C.u x) ∧
      (∀ᶠ y in 𝓝 (C.u x), j y ∈ C.D ∧ C.u (j y) = y) ∧
      ∀ᶠ y in 𝓝[C.D] x, j (C.u y) = y := by
  let F (y : X) := (C.u y,L.G y)
  let i : Vec m → Vec m × Vec c := fun z => (z,0)
  have hi : ContDiffAt ℝ 2 i (C.u x) := contDiffAt_id.prodMk contDiffAt_const
  have h₁ : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hs : ContDiffAt ℝ 2 F x := (L.projection x hx).prodMk (L.equations x hx)
  let e : X ≃L[ℝ] (Vec m × Vec c) :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap (L.rank x hx)).toContinuousLinearEquiv
  have hd : HasFDerivAt F (e : X →L[ℝ] (Vec m × Vec c)) x :=
    (hs.differentiableAt h₁).hasFDerivAt
  let g := hs.localInverse hd h₁
  let j := g ∘ i
  have hix {y : X} (hy : y ∈ C.D) : i (C.u y) = F y := by
    simp only [i, F, (L.feasible hy).2]
  have he : j (C.u x) = x := by
    rw [show j (C.u x) = g (i (C.u x)) from rfl, hix hx]
    exact hs.localInverse_apply_image hd h₁
  have hg : ContDiffAt ℝ 2 g (i (C.u x)) := by
    rw [hix hx]
    exact hs.to_localInverse hd h₁
  have hj : ContDiffAt ℝ 2 j (C.u x) := hg.comp _ hi
  have hstrict := hs.hasStrictFDerivAt' hd h₁
  have hleft : ∀ᶠ y in 𝓝 x, g (F y) = y := hstrict.eventually_left_inverse
  have hright : ∀ᶠ y in 𝓝 (i (C.u x)), F (g y) = y := by
    rw [hix hx]
    exact hstrict.eventually_right_inverse
  refine ⟨j,he,hj,L.connected_inverse hx he hj (hi.continuousAt.tendsto.eventually hright),?_⟩
  filter_upwards [self_mem_nhdsWithin, hleft.filter_mono nhdsWithin_le_nhds] with y hy h
  simpa only [j,comp_apply,hix hy] using h

include L in
theorem charted : C.Charted := by
  intro x hx
  obtain ⟨j,he,hj,hi,hleft⟩ := L.coordinates hx
  have hu : Tendsto C.u (𝓝[C.D] x) (𝓝 (C.u x)) := C.projection.continuousWithinAt
  refine ⟨j,?_⟩
  filter_upwards [self_mem_nhdsWithin, hleft, hu.eventually hi.eventually_nhds,
    hu.eventually (hj.eventually (by norm_num))] with y hy hl hr hd
  exact ⟨hl,hr,hd.continuousAt,(show ContDiffAt ℝ 2 C.f (j (C.u y)) by
    rw [hl]; exact L.smooth y hy).comp _ hd⟩

include L in
theorem smooth_chart {x : X} (hx : x ∈ C.D) {j : Vec m → X} (hj : C.ChartAt j x) :
    ContDiffAt ℝ 2 j (C.u x) := by
  obtain ⟨k,_,hk,_,hleft⟩ := L.coordinates hx
  refine hk.congr_of_eventuallyEq ?_
  have ht : Tendsto j (𝓝 (C.u x)) (𝓝 x) := by
    have ht := hj.2.2.1.tendsto
    rwa [hj.1] at ht
  filter_upwards [hj.2.1, ht.eventually (mem_nhdsWithin_iff_eventually.mp hleft)] with y hy he
  have he' := he hy.1
  rw [hy.2] at he'
  exact he'.symm

include L in
theorem critical_null : volume C.critical = 0 :=
  C.critical_null L.charted

end Level
end Sheet
end Feasibility.BlockWitness
