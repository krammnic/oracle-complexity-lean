import Feasibility.MeasurableQuery
import Feasibility.MeasureReplies
import Feasibility.Minimax

/-! # Randomized history strategies on explicit oracle classes

One tape and a list of previous replies determine the next query or
output. Histories are newest first. Costs count every call, even on runs
with incorrect outputs. The only required termination is almost sure
termination for each fixed input. No finite global depth is imposed.
-/
noncomputable section
namespace Feasibility.History
open Free Profile Disclosure.Simulation MeasureTheory
variable {X A Y : Type} {allowed : X → Prop}

/-- Exact stopping and call count from the indicated history. -/
inductive Halt (F : X → A) (p : List A → X ⊕ Y) : List A → Y → ℕ → Prop
  | output {l y} (act : p l = .inr y) : Halt F p l y 0
  | query {l x y k} (act : p l = .inl x) (next : Halt F p (F x :: l) y k) :
      Halt F p l y (k+1)

theorem halt_tree (t : Plan allowed A Y) (F : X → A) (p : List A → X ⊕ Y) (h : List A)
    (hh : ∀ l, p (l ++ h) = t.action l.reverse) :
    Halt F p h (t.eval F).1 (t.eval F).2 := by
  induction t generalizing h with
  | leaf y =>
    apply Halt.output
    simpa [Plan.action,Plan.eval] using hh []
  | ask q hq next ih =>
    apply Halt.query (x := q)
    · simpa [Plan.action] using hh []
    · apply ih
      intro l
      simpa [Plan.action] using hh (l ++ [F q])

/-- The state of the lower-bound policy is just the list of replies. -/
def policy (p : List A → X ⊕ X) : Policy X A (List A) where
  point l := (p l).elim id id
  finish l := (p l).isRight
  step l a := a :: l

theorem Halt.outcome {m S : ℕ} (O : Oracle m S X A) (θ : World m S)
    {p : List A → X ⊕ X} {l y k} (hh : Halt (O.reply θ) p l y k) :
    Outcome O (policy p) θ l (Disclosure.Visit.bit (O.good θ y)) k := by
  induction hh with
  | @output l y act =>
    have he : (policy p).finish l = true := by simp [policy,act]
    simpa [policy,act] using (Outcome.output (O := O) (θ := θ) (P := policy p) he)
  | @query l x y k act _ ih =>
    rw [Nat.cast_add,Nat.cast_one]
    apply Outcome.query
    · simp [policy,act]
    · simpa [policy,act] using ih

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace Y] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- On each fixed instance, measurable outputs and counts must agree
almost surely with a finite execution of the single preselected rule. -/
def budgets (ν : Measure Ω) (allowed : X → Prop)
    (cls : (X → A) → (Y → Prop) → Prop) : Set ℝ :=
  {Q | 0 ≤ Q ∧ ∃ p : Ω → List A → X ⊕ Y,
    Measurable (fun z : Ω × List A => p z.1 z.2) ∧
    (∀ ω l x, p ω l = .inl x → allowed x) ∧
    ∀ F good, cls F good → ∃ (out : Ω → Y) (N : Ω → ℕ),
      Measurable out ∧ Measurable N ∧ MeasurableSet {ω | good (out ω)} ∧
      Integrable (fun ω => (N ω : ℝ)) ν ∧ 2/3 ≤ ν.real {ω | good (out ω)} ∧
      (∫ ω, (N ω : ℝ) ∂ν) ≤ Q ∧ ∀ᵐ ω ∂ν, Halt F (p ω) [] (out ω) (N ω)}

/-- Even if the lower-bound test accepts additional outputs, every
successful run remains successful and the number of calls is unchanged. -/
theorem toPolicy {cls : (X → A) → (X → Prop) → Prop} {Q : ℝ}
    (hq : Q ∈ budgets ν allowed cls) :
    ∃ (H : Type) (P : Ω → Policy X A H) (h : Ω → H),
      ∀ {m S : ℕ} (O : Oracle m S X A) (θ : World m S),
      MeasurableSet {x | O.good θ x} →
      (∃ good, cls (O.reply θ) good ∧ ∀ x, good x → O.good θ x) →
      PerInput ν P h Q O θ := by
  classical
  obtain ⟨_,p,_,_,hp⟩ := hq
  refine ⟨List A,fun ω => policy (p ω),fun _ => [],?_⟩
  rintro m S O θ hm ⟨good,hg,hs⟩
  obtain ⟨out,N,ho,_,_,hi,ha,hc,he⟩ := hp _ _ hg
  refine ⟨{ω | O.good θ (out ω)},fun ω => (N ω : ℝ),hm.preimage ho,hi,?_,hc,?_⟩
  · exact ha.trans (measureReal_mono (fun ω hω => hs (out ω) hω))
  · filter_upwards [he] with ω hw
    simpa [Disclosure.Visit.bit,Set.indicator] using hw.outcome O θ

theorem compare [Inhabited X] [Inhabited A] {b v : ℝ}
    {cls : (X → A) → (Y → Prop) → Prop} (hb : 0 < b) (hv : 0 ≤ v)
    (up : ∃ g, MeasurableQuery.Strategy allowed g ∧ ∀ F good, cls F good →
      good (g F).1 ∧ 1 + ((g F).2 : ℝ) ≤ Query.upper*(1+cost b v))
    (lo : ∀ Q ∈ budgets ν allowed cls, 1+cost b v ≤ 1000000000000*(1+Q)) :
    Minimax.matchesRate (budgets ν allowed cls) b v := by
  let B := Query.upper*(1+cost b v) - 1
  obtain ⟨g,⟨t,_,hm,he,_⟩,hg⟩ := up
  have bi : B ∈ budgets ν allowed cls := by
    refine ⟨?_,fun _ l => t.action l.reverse,hm.comp (measurable_reverse.comp measurable_snd),
      fun _ l _ => t.legal l.reverse,?_⟩
    · have h1 := cost_nonneg hb hv
      have h2 : 1 ≤ Query.upper := by norm_num [Query.upper,factor,C,gain]
      unfold B
      nlinarith
    · intro F good hF
      obtain ⟨hy,hc⟩ := hg F good hF
      rw [← he] at hy hc
      refine ⟨fun _ => (t.eval F).1,fun _ => (t.eval F).2,measurable_const,measurable_const,
        by simp [hy],integrable_const _,?_,?_,?_⟩
      · norm_num [hy]
      · simpa using (show ((t.eval F).2 : ℝ) ≤ B by unfold B; linarith only [hc])
      · exact Filter.Eventually.of_forall fun _ => halt_tree t F _ [] (by simp)
  have hn : (budgets ν allowed cls).Nonempty := ⟨B,bi⟩
  have lb : ∀ Q ∈ budgets ν allowed cls, (1+cost b v)/1000000000000-1 ≤ Q := by
    intro Q hQ
    linarith only [lo Q hQ]
  have h1 := le_csInf hn lb
  have h2 := csInf_le (show BddBelow (budgets ν allowed cls) from ⟨_,lb⟩) bi
  unfold B at h2
  exact ⟨hn,by linarith only [h1],by linarith only [h2]⟩

end Feasibility.History
