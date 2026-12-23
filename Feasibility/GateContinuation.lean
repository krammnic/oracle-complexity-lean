import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Analytic continuation and simultaneous avoidance on a regular sheet

At each point the parameter projection and the equations together have
invertible derivative. Restrict their local analytic inverse to the zero
level. Connectedness propagates any equality holding on a relative
neighborhood. Finitely many analytic noncollisions at the trial hold
on a dense subset, irrespective of the number of older points.
-/

noncomputable section
namespace Feasibility.Gate
open Set Filter Topology Metric Function

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Only the equations and the strict (open) guard region define the sheet. -/
structure Level (D : Set X) (u : X → E) (g : X → F) where
  W : Set X
  guards : IsOpen W
  component : ∀ x ∈ D, D = connectedComponentIn {y ∈ W | g y = 0} x
  projection : AnalyticOnNhd ℝ u D
  equations : AnalyticOnNhd ℝ g D
  rank : ∀ x ∈ D, Bijective (fderiv ℝ (fun y => (u y,g y)) x)

namespace Level
variable {D : Set X} {u : X → E} {g : X → F}
    (L : Level D u g)

theorem feasible {x : X} (hx : x ∈ D) : x ∈ L.W ∧ g x = 0 := by
  exact connectedComponentIn_subset {y ∈ L.W | g y = 0} x (L.component x hx ▸ hx)

variable [FiniteDimensional ℝ X]
include L

theorem chart {x : X} (hx : x ∈ D) :
    ∃ (j : E → X) (r : ℝ), j (u x) = x ∧ 0 < r ∧
      AnalyticOnNhd ℝ j (ball (u x) r) ∧
      (∀ t ∈ ball (u x) r, j t ∈ D ∧ u (j t) = t) ∧
      ∀ᶠ y in 𝓝[D] x, u y ∈ ball (u x) r ∧ j (u y) = y := by
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  let G : X → E × F := fun z => (u z,g z)
  let i : E → E × F := fun t => (t,0)
  have hi : AnalyticAt ℝ i (u x) := analyticAt_id.prod analyticAt_const
  have hG : AnalyticAt ℝ G x := (L.projection x hx).prod (L.equations x hx)
  let e : X ≃L[ℝ] E × F :=
    (LinearEquiv.ofBijective (fderiv ℝ G x).toLinearMap (L.rank x hx)).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt G (e : X →L[ℝ] E × F) x := hG.hasStrictFDerivAt
  let H := hd.toPartialHomeomorph G
  have hsource : x ∈ H.source := hd.mem_toPartialHomeomorph_source
  let j := H.symm ∘ i
  have hiz {z : X} (hz : z ∈ D) : i (u z) = H z := by
    change (u z, (0:F)) = (u z,g z)
    rw [(L.feasible hz).2]
  have he : j (u x) = x := by
    simp only [j, comp_apply, hiz hx, H.left_inv hsource]
  have hj : AnalyticAt ℝ j (u x) := by
    have hinv : AnalyticAt ℝ (⇑H.symm) (i (u x)) := by
      rw [hiz hx]
      exact H.analyticAt_symm' (i := e) hsource hG rfl
    exact hinv.comp hi
  have hw : ∀ᶠ t in 𝓝 (u x), j t ∈ L.W :=
    hj.continuousAt.preimage_mem_nhds (L.guards.mem_nhds (by rw [he]; exact (L.feasible hx).1))
  have hright : ∀ᶠ t in 𝓝 (u x), G (j t) = i t := by
    have ht : i (u x) ∈ H.target := by rw [hiz hx]; exact H.map_source hsource
    filter_upwards [hi.continuousAt.preimage_mem_nhds (H.open_target.mem_nhds ht)] with t ht'
    exact H.right_inv ht'
  obtain ⟨r,hr,hall⟩ := Metric.eventually_nhds_iff.mp
    ((hw.and hright).and hj.eventually_analyticAt)
  let B := ball (u x) r
  have han : AnalyticOnNhd ℝ j B := fun t ht => (hall ht).2
  have him : j '' B ⊆ {y ∈ L.W | g y = 0} := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(hall ht).1.1,congrArg Prod.snd (hall ht).1.2⟩
  have hcon : IsPreconnected (j '' B) :=
    (convex_ball (u x) r).isPreconnected.image j han.continuousOn
  have hs : j '' B ⊆ D := by
    rw [L.component x hx]
    exact hcon.subset_connectedComponentIn ⟨_,mem_ball_self hr,he⟩ him
  refine ⟨j,r,he,hr,han,fun t ht => ⟨hs ⟨t,ht,rfl⟩,congrArg Prod.fst (hall ht).1.2⟩,?_⟩
  have hu : Tendsto u (𝓝[D] x) (𝓝 (u x)) := (L.projection x hx).continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, hu (ball_mem_nhds (u x) hr),
    mem_nhdsWithin_of_mem_nhds (H.open_source.mem_nhds hsource)] with y hy hy' hy''
  exact ⟨hy', by simp only [j, comp_apply, hiz hy, H.left_inv hy'']⟩

/-- Local zeros of analytic data on a component propagate globally.
No single chart is required to cover the entire sheet. -/
theorem continuation {f : X → ℝ} (hf : AnalyticOnNhd ℝ f D)
    {p : X} (hp : p ∈ D) (hz : ∀ᶠ y in 𝓝[D] p, f y = 0) :
    ∀ y ∈ D, f y = 0 := by
  let P (x : X) := ∀ᶠ y in 𝓝[D] x, f y = 0
  have hD : IsPreconnected D := by
    rw [L.component p hp]
    exact isPreconnected_connectedComponentIn
  have hloc (x) (hx : x ∈ D) : ∀ᶠ y in 𝓝[D] x, P x ↔ P y := by
    obtain ⟨j,r,_,_,ha,hi,hl⟩ := L.chart hx
    have hcomp : AnalyticOnNhd ℝ (f ∘ j) (ball (u x) r) :=
      fun t ht => (hf _ (hi t ht).1).comp (ha t ht)
    have hback : ∀ᶠ y in 𝓝 x, P x → P y := by
      by_cases h : P x
      · exact (eventually_nhdsWithin_iff.mp h).eventually_nhds.mono
          fun _ h' _ => eventually_nhdsWithin_iff.mpr h'
      · exact Eventually.of_forall fun _ hh => (h hh).elim
    filter_upwards [hl,hback.filter_mono nhdsWithin_le_nhds] with y hy hxy
    refine ⟨hxy,fun h => ?_⟩
    have he : (f ∘ j) =ᶠ[𝓝 (u y)] 0 := by
      have ht : Tendsto j (𝓝 (u y)) (𝓝 y) := by
        have hc := (ha _ hy.1).continuousAt.tendsto
        rwa [hy.2] at hc
      filter_upwards [isOpen_ball.mem_nhds hy.1, ht.eventually
        (eventually_nhdsWithin_iff.mp h)] with t ht' hz'
      exact hz' (hi t ht').1
    have hid := hcomp.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (u x) r).isPreconnected hy.1 he
    filter_upwards [hl] with z hzz
    rw [← hzz.2]
    exact hid hzz.1
  intro y hy
  have h := hD.induction₂ (fun x z => P x ↔ P z) hloc
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun _ _ _ _ h => h.symm) hp hy
  exact (eventually_nhdsWithin_iff.mp (h.mp hz)).self_of_nhds hy

/-- All fresh-query noncollisions hold simultaneously on a dense subset.
Only nonzero values at the trial, not a uniform separation, are needed. -/
theorem avoid {ι : Type*} [Fintype ι] (f : ι → X → ℝ) (hf : ∀ i, AnalyticOnNhd ℝ (f i) D)
    {p : X} (hp : p ∈ D) (hne : ∀ i, f i p ≠ 0) :
    D ⊆ closure {y ∈ D | ∀ i, f i y ≠ 0} := by
  classical
  have localHit (s : Finset ι) : ∀ x ∈ D, ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ∈ D ∧ ∀ i ∈ s, f i y ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun x hx _ hu => ⟨x,mem_of_mem_nhds hu,hx,by simp⟩
    | @insert i s _ ih =>
      intro x hx U hu
      obtain ⟨y,hy,hyD,hall⟩ := ih x hx (interior U) (interior_mem_nhds.mpr hu)
      have hn : ¬ ∀ᶠ z in 𝓝[D] y, f i z = 0 :=
        fun hh => hne i (L.continuation (hf i) hyD hh p hp)
      have hprev : ∀ᶠ z in 𝓝 y, ∀ j ∈ s, f j z ≠ 0 := by
        apply (eventually_all_finite s.finite_toSet).mpr
        exact fun j hj => (hf j _ hyD).continuousAt.eventually_ne (hall j hj)
      have hit : ∃ᶠ z in 𝓝[D] y, f i z ≠ 0 := by
        exact fun h => hn (h.mono fun _ hh => not_not.mp hh)
      have hu' : ∀ᶠ z in 𝓝 y, z ∈ U := mem_interior_iff_mem_nhds.mp hy
      obtain ⟨z,⟨hz,hold⟩,hnew⟩ := ((hit.and_eventually
        ((hu'.and hprev).filter_mono nhdsWithin_le_nhds)).and_eventually
          (eventually_mem_nhdsWithin)).exists
      exact ⟨z,hold.1,hnew,fun j hj => (Finset.mem_insert.mp hj).elim
        (fun e => e.symm ▸ hz) (hold.2 j)⟩
  intro x hx
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨y,hy,hyD,h⟩ := localHit Finset.univ x hx U hu
  exact ⟨y,hy,hyD,fun i => h i (Finset.mem_univ i)⟩

end Level
end Feasibility.Gate
