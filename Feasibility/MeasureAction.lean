import Feasibility.StreamPlan

/-! # Measurable decisions on finite reply histories

A finite history is padded to a stream for the query at the length of the
history. If there is no such query, the plan has already terminated and the
output of the padded run is independent of the padding. This works even for
histories that are incompatible with every admissible oracle. -/
noncomputable section
namespace Feasibility.Free
variable {X A Y : Type} {allowed : X → Prop}

/-- Reversing the convention for ordering replies preserves measurability. -/
theorem measurable_reverse [MeasurableSpace A] : Measurable (List.reverse (α := A)) := by
  have hn := measurable_length (measurable_id (α := List A))
  apply measurable_list
  · simp only [List.length_reverse]
    exact hn
  intro i
  have he : (fun l : List A => l.reverse[i]?) =
      (fun l => if i < l.length then l[l.length - 1 - i]? else none) := by
    funext l
    by_cases hi : i < l.length
    · rw [if_pos hi, List.getElem?_reverse hi]
    · rw [if_neg hi, List.getElem?_eq_none (by simpa using le_of_not_gt hi)]
  have hm : Measurable (fun z : List A × ℕ => z.1[z.2]?) :=
    measurable_from_prod_countable (measurable_entry measurable_id)
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const hn)
    (hm.comp (measurable_id.prodMk ((measurable_of_countable (fun n => n - 1 - i)).comp hn)))
    measurable_const

namespace Plan

def pad [Inhabited A] (l : List A) (i : ℕ) := l[i]?.getD default

theorem action_eq [Inhabited A] (p : Plan allowed A Y) (l : List A) :
    p.action l = Option.casesOn (motive := fun _ => X ⊕ Y) (p.query (pad l) l.length)
      (.inr (p.feed (pad l)).1) Sum.inl := by
  induction l generalizing p with
  | nil => cases p <;> rfl
  | cons a l ih =>
    cases p with
    | leaf => rfl
    | ask q hq next =>
      have he : (fun i => pad (a :: l) (i + 1)) = pad l := by
        funext i
        simp only [pad, List.getElem?_cons_succ]
      simp only [action, List.length_cons, query, feed, he,
        show pad (a :: l) 0 = a from rfl]
      exact ih (next a)

variable {T : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace A]
  [MeasurableSpace Y] [Inhabited X]

theorem Joint.action [Inhabited A] {p : T → Plan allowed A Y} (hp : Joint p) :
    Measurable (fun z : T × List A => (p z.1).action z.2) := by
  have hs : Measurable (pad (A := A)) := by
    refine measurable_pi_lambda _ (fun i => ?_)
    exact measurable_getD (measurable_entry measurable_id i) _
  have hn := measurable_length (measurable_id (α := List A))
  have hq : Measurable (fun z : T × List A => (p z.1).query (pad z.2) z.2.length) :=
    hp.atIndex measurable_fst (hs.comp measurable_snd) (hn.comp measurable_snd)
  have hy : Measurable (fun z : T × List A => ((p z.1).feed (pad z.2)).1) :=
    hp.result.fst.comp (measurable_fst.prodMk (hs.comp measurable_snd))
  have hc : Measurable (fun z : Y × Option X =>
      Option.casesOn (motive := fun _ => X ⊕ Y) z.2 (.inr z.1) Sum.inl) :=
    measurable_option measurable_snd (measurable_inr.comp measurable_fst)
      (g := fun _ => Sum.inl) (measurable_inl.comp measurable_snd)
  simp only [action_eq]
  exact hc.comp (hy.prodMk hq)

theorem Joint.program {p : T → Plan allowed (Option X) (Option X)} (hp : Joint p) :
    Measurable (fun z : T × List (Option X) => (p z.1).program z.2) :=
  hp.action.comp (measurable_fst.prodMk (measurable_reverse.comp measurable_snd))

end Plan
end Feasibility.Free
