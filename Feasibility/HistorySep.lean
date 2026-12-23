import Feasibility.HistoryModel

/-! # Separation with measurable decisions on finite histories

The input class includes oracles with no promised ball. A negative answer is
correct exactly when the prescribed ball does not exist. Restricting this class
to the nonempty hard instances recovers the successful transcripts used in
the separation lower bound. -/
noncomputable section
namespace Feasibility.History
open Free MeasureTheory Profile
variable {n : ℕ} {D r : ℝ} {Ω : Type*} [MeasurableSpace Ω]

def sepClass (n : ℕ) (D r : ℝ) (O : Query.Space n → Option (Query.Space n))
    (good : Option (Query.Space n) → Prop) : Prop :=
  ∃ S : Set (Query.Space n), Convex ℝ S ∧ Measurable O ∧ Free.valid S O ∧
    (∀ q, O q = none ↔ q ∈ S) ∧
    ∀ y, good y ↔
      (∃ u, y = some u ∧ u ∈ S) ∨
      (y = none ∧ ¬ ∃ z, ‖z‖ ≤ D ∧ ∀ u, ‖u-z‖ ≤ r → u ∈ S)

/-- On a promised instance a successful algorithm must return a point. -/
theorem sepClass_of_valid {O : Query.Space n → Option (Query.Space n)}
    (hO : Separation.Valid D r O) :
    sepClass n D r O (fun y => ∃ x, y = some x ∧ O x = none) := by
  refine ⟨{x | O x = none}, hO.convex, Free.sep_measurable hO, ?_, fun _ => Iff.rfl, ?_⟩
  · intro q
    cases h : O q with
    | none => exact Or.inl ⟨rfl, h⟩
    | some a => exact Or.inr ⟨a, rfl, hO.reject _ _ h⟩
  · intro y
    exact ⟨Or.inl, fun hy => hy.resolve_right (fun h => h.2 hO.ball)⟩

/-- Membership is observable from an oracle response. The negative-ball test is fixed for this input. -/
theorem sepClass.good_measurable {O : Query.Space n → Option (Query.Space n)}
    {good : Option (Query.Space n) → Prop} (hc : sepClass n D r O good) :
    MeasurableSet {y | good y} := by
  obtain ⟨S, _, hm, _, hS, hg⟩ := hc
  refine measurableSet_setOf.mpr (measurable_cases ?_)
  have he : {x | good (some x)} = {x | (O x).isSome = false} := by
    ext x
    simp [hg, ← hS]
  rw [← measurableSet_setOf, he]
  exact measurable_isSome hm (measurableSet_singleton false)

theorem Halt.wins {X : Type} {O : X → Option X} {p : Separation.Program X}
    {l : List (Option X)} {y : Option X} {k : ℕ} (h : Halt O p l y k)
    (hy : ∃ x, y = some x ∧ O x = none) : Separation.Wins O p l k := by
  induction h with
  | output act =>
    obtain ⟨x, rfl, hx⟩ := hy
    exact .output act hx
  | query act _ ih => exact .query act (ih hy)

variable (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem separation (hn : 0 < n) (hD : 0 ≤ D) (hr : 0 < r) :
    Minimax.matchesRate (budgets ν (fun _ => True) (sepClass n D r)) n (D^2/r^2) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  refine compare hp (by positivity) ?_ ?_
  · obtain ⟨g, _, hg, hs⟩ := MeasurableQuery.separation hn hr D
    refine ⟨g, hg, ?_⟩
    rintro O good ⟨S, _, _, hO, _, hgood⟩
    exact ⟨(hgood _).mpr (hs S O hO).1, (hs S O hO).2⟩
  · rintro Q ⟨hQ, p, _, _, h⟩
    have hs : Separation.Solves ν p D r Q := by
      intro O hO
      obtain ⟨out, N, _, _, hA, hN, hp', hcost, hh⟩ := h O _ (sepClass_of_valid hO)
      refine ⟨_, N, hA, hN, hp', hcost, ?_⟩
      filter_upwards [hh] with ω hw
      exact fun ha => hw.wins ha
    linarith only [Theorem24.separation hn hD hr hQ hs, hQ]

end Feasibility.History
