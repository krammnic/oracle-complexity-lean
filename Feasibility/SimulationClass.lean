import Feasibility.SimulationSmooth

/-!
# Oracle guarantees in ordinary Euclidean coordinates

The randomized policy is fixed before the input is chosen. Its per-input
guarantee quantifies over the ordinary success event and ordinary query
count, without referring to any enlarged transcript or disclosure tree.
-/
noncomputable section
namespace Feasibility.Disclosure.Simulation

open Feasibility.Screening.Cubes MeasureTheory
open scoped Classical
variable {m S n k : ℕ} {Ω H X Y : Type*} [MeasurableSpace Ω]

/-- A success event of probability at least 2/3 and a query cost of
expectation at most Q, with both matched to the actual executions. -/
def PerInput (ν : Measure Ω) (P : Ω → Policy X Y H) (h : Ω → H) (Q : ℝ)
    (O : Oracle m S X Y) (θ : World m S) : Prop :=
  ∃ (A : Set Ω) (C : Ω → ℝ), MeasurableSet A ∧ Integrable C ν ∧
    2 / 3 ≤ ν.real A ∧ (∫ ω, C ω ∂ν) ≤ Q ∧
    ∀ᵐ ω ∂ν, Outcome O (P ω) θ (h ω) (A.indicator (1 : Ω → ℝ) ω) (C ω)

theorem masked_bound {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : Ω → Policy X Y H} {h : Ω → H} {Q : ℝ} {O : Oracle m S X Y}
    (hm : 0 < m) (hmask : Masks O) (hper : ∀ θ, PerInput ν P h Q O θ) :
    (m : ℝ)*S ≤ 45*(1+Q) := by
  haveI : Nonempty (World m S) := ⟨fun _ => (true,⟨0,by omega⟩)⟩
  unfold PerInput at hper
  choose A C ha hc hs hq hr using hper
  have exp := experiment hm (screening_of_masks hm hmask) P h A C Q ha hc hs hq hr
  exact Tree.tape_query_lower_bound hm A C Q ha hc hs hq exp.simulation

/-- Smooth inputs use the exact derivative oracle. The minimizer is
within distance D of zero, which suffices for a worst-case lower bound. -/
def Smooth (O : Oracle m S (V n) (ℝ × V n)) (θ : World m S) (μ L D δ : ℝ) : Prop :=
  let f := fun x => (O.reply θ x).1
  let g := fun x => (O.reply θ x).2
  ∃ y : V n, ‖y‖ ≤ D ∧ (∀ x, f y ≤ f x) ∧
    ConvexOn ℝ Set.univ (fun x => f x - μ/2 * ‖x‖^2) ∧
    (∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    (∀ x z, ‖g x - g z‖ ≤ L * ‖x-z‖) ∧
    (∀ x, O.good θ x ↔ f x - f y ≤ δ)

/-- The Euclidean coordinate split is an exact linear isometry. -/
def coordinates (hmn : m ≤ n) : V n ≃ₗᵢ[ℝ] Data.Full m (n-m) := by
  have hd : Module.finrank ℝ (Data.Full m (n-m)) = n := by
    rw [(WithLp.linearEquiv 2 ℝ (V m × V (n-m))).finrank_eq,Module.finrank_prod,
      finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
    omega
  exact ((stdOrthonormalBasis ℝ (Data.Full m (n-m))).reindex (finCongr hd)).repr.symm

namespace Parameters
variable (p : Parameters m S) (e : V n ≃ₗᵢ[ℝ] Data.Full m k)

/-- Evaluate the padded objective in the given coordinates. Pull the
returned gradient back by the inverse isometry. -/
def ambient : Oracle m S (V n) (ℝ × V n) where
  reply θ x := (((p.paddedOracle k).reply θ (e x)).1,
    e.symm ((p.paddedOracle k).reply θ (e x)).2)
  good θ x := (p.paddedOracle k).good θ (e x)

theorem ambient_masks : Masks (p.ambient e) := by
  intro s x base
  obtain ⟨w,hw⟩ := p.padded_masks k s (e x) base
  refine ⟨w,?_⟩
  intro θ η hθ hη j hj hlo hmask
  obtain ⟨he,hg⟩ := hw θ η hθ hη j hj hlo hmask
  exact ⟨by simp only [ambient,he],hg⟩

theorem ambient_smooth (θ : World m S) :
    Smooth (p.ambient e) θ p.μ p.L p.R p.δ := by
  let D := p.data θ
  let y := Data.liftPoint k (D.c S)
  refine ⟨e.symm y,?_,?_,?_,?_,?_,?_⟩
  · rw [e.symm.norm_map,show y = Data.liftPoint k (D.c S) from rfl,Data.liftNorm]
    apply (D.center_radius S rfl p.hR ?_).le
    change p.R / Real.sqrt m / 64^(0:ℕ) = _
    rw [pow_zero,div_one]
  · intro x
    change D.padded S k (e (e.symm y)) ≤ D.padded S k (e x)
    rw [e.apply_symm_apply]
    exact D.pad_min S k (e x)
  · change ConvexOn ℝ Set.univ (fun x => D.padded S k (e x) - D.μ/2 * ‖x‖^2)
    have hc := (D.pad_convex S k).comp_linearMap e.toLinearEquiv.toLinearMap
    change ConvexOn ℝ Set.univ (fun x => D.padded S k (e x) - D.μ/2 * ‖e x‖^2) at hc
    simpa only [e.norm_map] using hc
  · intro x
    let T : V n →L[ℝ] Data.Full m k := e.toContinuousLinearEquiv.toContinuousLinearMap
    have hh := (D.pad_derivative S k (T x)).comp x (T.hasFDerivAt (x := x))
    have hg : (innerSL ℝ (D.paddedGrad S k (T x))).comp T =
        innerSL ℝ (e.symm (D.paddedGrad S k (T x))) := by
      ext z
      exact (e.symm.inner_map_eq_flip _ z).symm
    rw [hg] at hh
    exact hh
  · intro x z
    change ‖e.symm (D.paddedGrad S k (e x)) - e.symm (D.paddedGrad S k (e z))‖ ≤ _
    rw [← map_sub, e.symm.norm_map]
    have hh := D.pad_lipschitz S k (e x) (e z)
    rw [← map_sub,e.norm_map,show D.B+D.μ = p.L from sub_add_cancel _ _] at hh
    exact hh
  · intro x
    change D.padded S k (e x) - D.padded S k y ≤ p.δ ↔
      D.padded S k (e x) - D.padded S k (e (e.symm y)) ≤ p.δ
    rw [e.apply_symm_apply]

end Parameters
end Feasibility.Disclosure.Simulation
