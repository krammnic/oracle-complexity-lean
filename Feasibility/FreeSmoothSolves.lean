import Feasibility.FreeSmoothAccess
import Feasibility.FreeOraclesPolicy
import Feasibility.SimulationProfile

/-! # Exact first-order upper bounds in the smooth lower-bound model

The initial state is fixed independently of the input. All tapes use
the same policy and the same state. The goal predicate in each input
is established using only the supplied value and gradient map.
-/
noncomputable section
namespace Feasibility.Free.Lift
open Disclosure.Simulation MeasureTheory Profile
variable {n : ℕ} {D L μ δ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  (ν : Measure Ω) [IsProbabilityMeasure ν]

abbrev SmoothPlan (n : ℕ) :=
  Plan (fun _ : V (Fin n) => True) (ℝ × V (Fin n)) (V (Fin n))

theorem smooth_solves (hn : 0 < n) (D : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ t : SmoothPlan n, SolvesSmooth ν (fun _ => Plan.policy) (fun _ => t)
      ((factor+1)*(1+cost n (D*Real.sqrt (L/δ)))) 0 L D δ := by
  have hp : 1 ≤ (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  obtain ⟨t,ht⟩ := (plain_access (0 : V (Fin n)) D L δ).plan
  refine ⟨t,?_⟩
  intro m S O θ hO
  obtain ⟨y,hy,hmin,hconv,hder,hgrad,hok⟩ := hO
  simp only [zero_div,zero_mul,sub_zero] at hconv
  obtain ⟨hg,hc⟩ := smooth (D:=D) hder hconv hgrad hp hL hδ hmin 0 (by rw [zero_sub,norm_neg]; exact hy)
  rw [Fintype.card_fin] at hc
  apply Plan.per_input ν t O θ
  · rw [ht]
    exact (hok _).mpr hg
  · rw [ht]
    exact hc

theorem strong_smooth_solves (hn : 0 < n) (D : ℝ) (hμ : 0 < μ)
    (hr : 1 ≤ L/μ) (hδ : 0 < δ) :
    ∃ t : SmoothPlan n, SolvesSmooth ν (fun _ => Plan.policy) (fun _ => t)
      ((factor+1)*(1+cost (min (n:ℝ) (Real.sqrt (L/μ))) (D*Real.sqrt (L/δ)))) μ L D δ := by
  have hp : 1 ≤ (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  have hL : 0 < L := hμ.trans_le ((one_le_div hμ).mp hr)
  obtain ⟨t,ht⟩ := (strong_access (0 : V (Fin n)) D L μ δ).plan
  refine ⟨t,?_⟩
  intro m S O θ hO
  obtain ⟨y,hy,hmin,hconv,hder,hgrad,hok⟩ := hO
  obtain ⟨hg,hc⟩ := strong_smooth (D:=D) hder hconv hgrad hp hL hμ hr hδ hmin 0
    (by rw [zero_sub,norm_neg]; exact hy)
  rw [Fintype.card_fin] at hc
  apply Plan.per_input ν t O θ
  · rw [ht]
    exact (hok _).mpr hg
  · rw [ht]
    exact hc

end Feasibility.Free.Lift
