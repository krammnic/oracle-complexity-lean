import Feasibility.NearOracle
import Feasibility.Transition

/-! # The additional query lower bound for 1 < L/μ ≤ 2 in Section 2 -/
noncomputable section
namespace Feasibility.Boundary
open Screening.Cubes Disclosure.Simulation MeasureTheory

variable {n : ℕ} {D μ L δ Q : ℝ} {Ω H : Type*}
  [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {P : Ω → Policy (V n) (ℝ × V n) H} {h : Ω → H}

/-- One numerical constant suffices even as L decreases to μ.
Lean's log at zero is zero, giving the additive 1 at D = 0. -/
theorem query_lower (hn : 0 < n) (hD : 0 ≤ D) (hm : 0 < μ)
    (hl : μ < L) (hu : L ≤ 2*μ) (hd : 0 < δ) (hQ : 0 ≤ Q)
    (solve : SolvesSmooth ν P h Q μ L D δ) :
    1 + max 0 (Real.log (D * Real.sqrt (L/δ))) / Real.log ((L+μ)/(L-μ)) ≤
      462*(1+Q) := by
  rcases hD.eq_or_lt with he|hp
  · rw [← he,zero_mul,Real.log_zero,max_self,zero_div]
    linarith
  exact Transition.rate_of_hidden hp.le hm hl hu hd hQ (Near.hidden_signs hn hp hm hl hu solve)

end Feasibility.Boundary
