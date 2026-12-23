import Feasibility.Separation
import Feasibility.LipschitzClass
import Feasibility.IntervalOracle
import Feasibility.SimulationBounded

/-!
# Theorem 2.4 (query lower bounds), all five rows of Table 1

Each result is stated directly in Euclidean dimension n, for an arbitrary
external probability space and per-input query budget Q in expectation.
The initial point for smooth instances is fixed to zero, which suffices
for a worst-case bound. The hard subclass contains no adaptive oracle.
The only algorithmic assumptions are the per-input success and query
requirements, including the actual run semantics. There is no assumption
of a disclosure bound, simulation tree, or arithmetic complexity result.

* Separation.Solves uses a decision rule on histories of oracle replies.
* LipschitzLower.Solves and Disclosure.Simulation.SolvesSmooth allow an
  arbitrary internal state type with a transition after each reply.
* Degenerate parameters are included by the additive 1 convention.
-/

noncomputable section
namespace Feasibility.Theorem24
open Profile MeasureTheory Screening.Cubes Disclosure.Simulation

variable {n : ℕ} {D r G L δ μ Q : ℝ} {Ω H : Type*}
  [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {P : Ω → Policy (V n) (ℝ × V n) H} {h : Ω → H}

/-- Row 1. The constructed intersection of halfspaces has Borel fibers
and admits a closed ball of radius r with center in the prescribed ball. -/
theorem separation {p : Ω → Separation.Program (V n)}
    (hn : 0 < n) (hD : 0 ≤ D) (hr : 0 < r) (hQ : 0 ≤ Q)
    (solve : Separation.Solves ν p D r Q) :
    1 + cost n (D^2/r^2) ≤ 193 * (1+Q) :=
  Separation.query_lower hn hr hD hQ solve

theorem trivial_scale {b v : ℝ} (hv : v = 0) (hQ : 0 ≤ Q) :
    1 + cost b v ≤ 1 + Q := by simpa [hv, cost] using hQ

/-- Row 2. The hard subclass admits continuous value and subgradient replies. -/
theorem lipschitz (hn : 0 < n) (hD : 0 ≤ D) (hG : 0 ≤ G) (hδ : 0 < δ)
    (hQ : 0 ≤ Q) (solve : LipschitzLower.Solves ν P h 0 G D δ Q) :
    1 + cost n ((G*D/δ)^2) ≤ (1 + 2948400 * 65536) * (1+Q) := by
  rcases hD.eq_or_lt with he|hd
  · have := trivial_scale (b := n) (v := (G*D/δ)^2) (by simp [← he]) hQ
    linarith
  rcases hG.eq_or_lt with he|hg
  · have := trivial_scale (b := n) (v := (G*D/δ)^2) (by simp [← he]) hQ
    linarith
  exact LipschitzLower.ordinary hn hg hd hδ hQ solve

/-- Row 3. Both strong-convexity regimes are included. -/
theorem lipschitz_strong (hn : 0 < n) (hμ : 0 < μ) (hD : 0 < D)
    (hd : μ*D ≤ G/2) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (solve : LipschitzLower.Solves ν P h μ G D δ Q) :
    1 + cost n (min ((G*D/δ)^2) (G^2/(μ*δ))) ≤ (1 + 2948400 * 65536) * (1+Q) :=
  LipschitzLower.strong hn (by linarith [mul_pos hμ hD]) hD hδ hμ hd hQ solve

/-- Row 4. Exact value and gradient replies. -/
theorem smooth (hn : 0 < n) (hD : 0 ≤ D) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hQ : 0 ≤ Q) (solve : SolvesSmooth ν P h Q 0 L D δ) :
    1 + cost n (D*Real.sqrt (L/δ)) ≤ (1 + 2948400 * 2048) * (1+Q) := by
  rcases hD.eq_or_lt with he|hd
  · have := trivial_scale (b := n) (v := D*Real.sqrt (L/δ)) (by simp [← he]) hQ
    linarith
  rcases hL.eq_or_lt with he|hl
  · have := trivial_scale (b := n) (v := D*Real.sqrt (L/δ)) (by simp [← he]) hQ
    linarith
  exact smooth_convex hn hd hl hδ hQ solve

/-- Row 5. The interval construction covers q ≤ 2048 and the nested cubes
cover q ≥ 2048. The constants are numerical and uniform, not optimized. -/
theorem smooth_strong (hn : 0 < n) (hD : 0 ≤ D) (hμ : 0 < μ) (hl : 2 ≤ L/μ)
    (hδ : 0 < δ) (hQ : 0 ≤ Q) (solve : SolvesSmooth ν P h Q μ L D δ) :
    1 + cost (min (n:ℝ) (Real.sqrt (L/μ))) (D*Real.sqrt (L/δ)) ≤
      1000000000000*(1+Q) := by
  have hh := (le_div_iff₀ hμ).mp hl
  have hL : 0 < L := by linarith
  rcases hD.eq_or_lt with he|hd
  · have := trivial_scale (b := min (n:ℝ) (Real.sqrt (L/μ)))
      (v := D*Real.sqrt (L/δ)) (by simp [← he]) hQ
    linarith
  rcases le_total (Real.sqrt (L/μ)) 2048 with hq|hq
  · exact Intervals.bounded hn hd hμ hh hδ hq hQ (Intervals.hidden_signs hn hd hμ hh solve)
  · linarith only [smooth_strong_large hn hd hμ hL hδ hq hQ solve,hQ]

end Feasibility.Theorem24
