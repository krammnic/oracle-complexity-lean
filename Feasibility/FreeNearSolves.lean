import Feasibility.FreeSmoothSolves

/-! # Exact first-order access at the transition in curvature

The number of steps is the first passing test of the public scalar
recurrence in Reductions.Near. Each update uses one reply. At coincident
curvatures a single query computes a global minimizer.
-/
noncomputable section
namespace Feasibility.Free.Lift
open Disclosure.Simulation MeasureTheory Reductions
variable {d : Type} [Fintype d] {n : ℕ} {D L μ δ : ℝ}

theorem near_access (o : V d) (L μ : ℝ) (k : ℕ) :
    Can d (fun O => (Reductions.Near.run (fun x => (O x).2) L μ o k,k)) := by
  induction k with
  | zero => exact Access.done o
  | succ k ih =>
    exact ih.bind (f := fun q O => (q - (2/(L+μ)) • (O q).2,1))
      (fun q => Access.one (allowed:=fun _ => True) q trivial
        (fun a : ℝ × V d => q - (2/(L+μ)) • a.2))

theorem equal_access (o : V d) (L : ℝ) :
    Can d (fun O => (o - L⁻¹ • (O o).2,1)) :=
  Access.one (allowed:=fun _ => True) o trivial (fun a : ℝ × V d => o - L⁻¹ • a.2)

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Sharp at the boundary μ < L ≤ 2μ. This upper bound alone holds
throughout the full range μ < L. -/
theorem near_solves (n : ℕ) (hD : 0 ≤ D) (hμ : 0 < μ)
    (hlt : μ < L) (hδ : 0 < δ) :
    ∃ t : SmoothPlan n, SolvesSmooth ν (fun _ => Plan.policy) (fun _ => t)
      (1 + max 0 (Real.log (D*Real.sqrt (L/δ))) / Real.log ((L+μ)/(L-μ))) μ L D δ := by
  have hK : 0 ≤ D*Real.sqrt (L/δ) := by positivity
  let k := Reductions.Near.first hμ hlt hK
  obtain ⟨t,ht⟩ := (near_access (0 : V (Fin n)) L μ k).plan
  refine ⟨t,?_⟩
  intro m S O θ hO
  obtain ⟨y,hy,hmin,hconv,hder,hgrad,hok⟩ := hO
  obtain ⟨hg,hc⟩ := Reductions.Near.first_accuracy (D:=D) hder hconv hgrad hμ hlt hmin 0
    (by rw [zero_sub,norm_neg]; exact hy) hδ hK rfl
  apply Plan.per_input ν t O θ
  · rw [ht]
    exact (hok _).mpr hg
  · rw [ht]
    exact hc

/-- At μ = L the one-call answer is exact, including for δ = 0. -/
theorem equal_solves (n : ℕ) (D : ℝ) (hL : 0 < L) (hδ : 0 ≤ δ) :
    ∃ t : SmoothPlan n, SolvesSmooth ν (fun _ => Plan.policy) (fun _ => t) 1 L L D δ := by
  obtain ⟨t,ht⟩ := (equal_access (0 : V (Fin n)) L).plan
  refine ⟨t,?_⟩
  intro m S O θ hO
  obtain ⟨y,_,_,hconv,hder,hgrad,hok⟩ := hO
  have hg := Reductions.Near.equal hder hconv hgrad hL 0 y
  apply Plan.per_input ν t O θ
  · rw [ht]
    exact (hok _).mpr ((sub_nonpos.mpr hg).trans hδ)
  · rw [ht]
    exact (Nat.cast_one (R:=ℝ)).le

end Feasibility.Free.Lift
