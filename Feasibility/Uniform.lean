import Feasibility.Averaging
import Feasibility.Profile

/-! # From valid disclosure experiments to uniform lower profiles

This is a conditional theorem. The input instance family and the link from a
solver to a valid experiment are explicit. The numerical choice of m, use of
the aspect-ratio bounds, randomized-tape averaging and conversion to a query
bound are proved here. No asymptotic notation or unspecified constants occur.
-/
noncomputable section
namespace Feasibility.Uniform
open MeasureTheory Feasibility.Profile Feasibility.Disclosure.Tree

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Every input has a measurable success event. The tree is required to
dominate the solver's conditional success with at most one extra query. -/
structure Experiment (ν : Measure Ω) (m S : ℕ) (Q : ℝ)
    (A : ι → Set Ω) (C : ι → Ω → ℝ) : Prop where
  measurable : ∀ i, MeasurableSet (A i)
  integrable : ∀ i, Integrable (C i) ν
  succeeds : ∀ i, 2 / 3 ≤ ν.real (A i)
  budget : ∀ i, (∫ ω, C i ω ∂ν) ≤ Q
  simulation : ∀ᵐ ω ∂ν, ∃ t : Feasibility.Disclosure.Tree,
    Run (m := m) (S := S) t false (fun _ => 128 * m) ∧
    inputMean (fun i => (A i).indicator (1 : Ω → ℝ)) ω ≤ t.success ∧
    t.calls false ≤ inputMean C ω + 1

variable {n S : ℕ} {R Q : ℝ} {A : ι → Set Ω} {C : ι → Ω → ℝ}

theorem smooth {K q : ℝ}
    (hn : 0 < n) (hv : 2048 ≤ K) (hq : 2048 ≤ q) (hQ : 0 ≤ Q)
    (hR : (K / (dimension n K q 2048:ℝ))^2 / 65536 ≤ R)
    (hs : 1 ≤ S) (hS : R ≤ (4096:ℝ)^S)
    (h : Experiment ν (dimension n K q 2048) S Q A C) :
    1 + cost (min (n:ℝ) q) K ≤ (1 + 2948400 * 2048)*(1+Q) := by
  obtain ⟨hm, _, hmk, _, _⟩ :=
    dimension_spec hn (by norm_num : (1:ℝ) ≤ 2048) hv hq
  have hm' : (0:ℝ) < dimension n K q 2048 := by exact_mod_cast hm
  obtain ⟨hr, hu⟩ := smooth_ratio ((le_div_iff₀ hm').mpr hmk) hR
  exact from_disclosures hn (by norm_num) hv hq hQ hr hu hs hS
    (tape_query_lower_bound hm A C Q h.measurable h.integrable h.succeeds h.budget h.simulation)

theorem nonsmooth {V : ℝ}
    (hn : 0 < n) (hv : 65536 ≤ V) (hQ : 0 ≤ Q)
    (hR : let t := V / (dimension n V (max (n:ℝ) V) 65536:ℝ)
          min (Real.sqrt t / 32) (t / 12800) ≤ R)
    (hs : 1 ≤ S) (hS : R ≤ (4096:ℝ)^S)
    (h : Experiment ν (dimension n V (max (n:ℝ) V) 65536) S Q A C) :
    1 + cost n V ≤ (1 + 2948400 * 65536)*(1+Q) := by
  have hq : 65536 ≤ max (n:ℝ) V := hv.trans (le_max_right _ _)
  obtain ⟨hm, _, hmv, _, _⟩ :=
    dimension_spec hn (by norm_num : (1:ℝ) ≤ 65536) hv hq
  have hm' : (0:ℝ) < dimension n V (max (n:ℝ) V) 65536 := by exact_mod_cast hm
  obtain ⟨hr, hu⟩ := nonsmooth_ratio ((le_div_iff₀ hm').mpr hmv) hR
  have hf := from_disclosures hn (by norm_num) hv hq hQ hr hu hs hS
    (tape_query_lower_bound hm A C Q h.measurable h.integrable h.succeeds h.budget h.simulation)
  rw [min_eq_left (le_max_left _ _)] at hf
  exact hf

end Feasibility.Uniform
