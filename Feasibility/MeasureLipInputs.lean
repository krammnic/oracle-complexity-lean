import Feasibility.Adaptive

/-! # Closing a measurable strategy against a family of oracles

A decision tree receives a stream of replies. To evaluate the tree on an
actual oracle, supply the replies to its own earlier queries in order.
The oracle family must be jointly measurable in the input and the query.
No measurable structure on the set of all functions is assumed. -/

noncomputable section
namespace Feasibility.Free
variable {X A Y : Type} {allowed : X → Prop}

namespace Plan

/-- Fill unused positions after the algorithm stops with an arbitrary
fixed reply. This does not evaluate the oracle after termination. -/
def answers (F : X → A) (a : A) : Plan allowed A Y → ℕ → A
  | .leaf _, _ => a
  | .ask q _ _, 0 => F q
  | .ask q _ k, i+1 => answers F a (k (F q)) i

theorem feed_answers (p : Plan allowed A Y) (F : X → A) (a : A) :
    p.feed (p.answers F a) = p.eval F := by
  induction p with
  | leaf => rfl
  | ask q hq k ih => simp only [feed,answers,eval,ih]

theorem answers_query (p : Plan allowed A Y) (F : X → A) (a : A) (i : ℕ) :
    p.answers F a i = ((p.query (p.answers F a) i).map F).getD a := by
  induction p generalizing i with
  | leaf => rfl
  | ask q hq k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [query,answers]
      exact ih _ _

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y]
    {p : T → Plan allowed A Y} {t : Ω → T} {F : Ω → X → A}

private theorem observe {q : Ω → Option X} (hq : Measurable q)
    (hF : Measurable (fun z : Ω × X => F z.1 z.2)) (a : A) :
    Measurable (fun u => ((q u).map (F u)).getD a) := by
  rcases isEmpty_or_nonempty X with h|hX
  · have he : q = fun _ => none := by
      funext u
      cases q u with
      | none => rfl
      | some x => exact isEmptyElim x
    rw [he]
    exact measurable_const (a := a)
  obtain ⟨x⟩ := hX
  have hc : Measurable (fun v : Option X => v.isSome) :=
    measurable_isSome measurable_id
  have hx : Measurable (fun v : Option X => v.getD x) :=
    measurable_getD measurable_id x
  have he : (fun u => ((q u).map (F u)).getD a) =
      fun u => if (q u).isSome then F u ((q u).getD x) else a := by
    funext u
    cases q u <;> rfl
  rw [he]
  exact Measurable.ite ((hc.comp hq) (measurableSet_singleton true))
    (hF.comp (measurable_id.prodMk (hx.comp hq))) measurable_const

/-- Causality justifies replacing all replies from index `i` onward
by constants before computing the query at index `i`. -/
theorem Joint.answers (hp : Joint p) (ht : Measurable t)
    (hF : Measurable (fun z : Ω × X => F z.1 z.2)) (a : A) :
    Measurable (fun u => (p (t u)).answers (F u) a) := by
  let s := fun u => (p (t u)).answers (F u) a
  change Measurable s
  apply measurable_pi_lambda
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let r := fun u j => if j < i then s u j else a
    have hr : Measurable r := by
      apply measurable_pi_lambda
      intro j
      by_cases hj : j < i
      · simp only [r,if_pos hj]; exact ih j hj
      · simp only [r,if_neg hj]; exact measurable_const
    have hq := (hp.queries i).comp (ht.prodMk hr)
    have he : (fun u => s u i) =
        fun u => (((p (t u)).query (r u) i).map (F u)).getD a := by
      funext u
      change (p (t u)).answers (F u) a i = _
      rw [answers_query,query_prefix _ _ (r u) i (fun j hj => (if_pos hj).symm)]
    rw [he]
    exact observe hq hF a

theorem Joint.query (hp : Joint p) (ht : Measurable t)
    (hF : Measurable (fun z : Ω × X => F z.1 z.2)) (a : A) (i : ℕ) :
    Measurable (fun u => (p (t u)).query ((p (t u)).answers (F u) a) i) :=
  (hp.queries i).comp (ht.prodMk (hp.answers ht hF a))

theorem Joint.eval [Nonempty A] (hp : Joint p) (ht : Measurable t)
    (hF : Measurable (fun z : Ω × X => F z.1 z.2)) :
    Measurable (fun u => (p (t u)).eval (F u)) := by
  let a := Classical.arbitrary A
  have hh := hp.result.comp (ht.prodMk (hp.answers ht hF a))
  simpa only [Function.comp_def,feed_answers] using hh

end Plan

theorem Adaptive.measurable_eval {T : Type} {Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y] [Nonempty A]
    {k : T → (X → A) → Y × ℕ} {t : Ω → T} {F : Ω → X → A}
    (hk : Adaptive allowed k) (ht : Measurable t)
    (hF : Measurable (fun z : Ω × X => F z.1 z.2)) :
    Measurable (fun u => k (t u) (F u)) := by
  obtain ⟨p,hp,he⟩ := hk
  simpa only [he] using hp.eval ht hF

end Feasibility.Free
