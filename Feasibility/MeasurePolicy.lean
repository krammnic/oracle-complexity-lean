import Feasibility.MeasureAction

/-! # Measurable policies in the lower-bound execution model

Observe the action on any finite history, with the most recent reply last.
Stop is absorbing, so appending replies after a stop has no effect.
No measurable structure on the internal state type is needed.
-/
noncomputable section
namespace Feasibility.Free
open Disclosure.Simulation
variable {X A H : Type} {allowed : X → Prop}

/-- At the end of the given history, return the next query or final output. -/
def decision (P : Policy X A H) (h : H) : List A → X ⊕ X
  | [] => if P.finish h then .inr (P.point h) else .inl (P.point h)
  | a :: l => if P.finish h then .inr (P.point h) else decision P (P.step h a) l

theorem Plan.decision_eq (p : Plan allowed A X) (l : List A) :
    decision Plan.policy p l = p.action l := by
  induction l generalizing p with
  | nil => cases p <;> rfl
  | cons a l ih =>
    cases p with
    | leaf => rfl
    | ask q hq k => exact ih (k a)

theorem Plan.legal {Y : Type} (p : Plan allowed A Y) (l : List A) {x : X}
    (hx : p.action l = .inl x) : allowed x := by
  induction l generalizing p with
  | nil =>
    cases p with
    | leaf => contradiction
    | ask q hq k =>
      have : q = x := Sum.inl.inj hx
      exact this ▸ hq
  | cons a l ih =>
    cases p with
    | leaf => contradiction
    | ask q hq k => exact ih (k a) hx

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]

/-- Joint measurability on tape and transcript, plus legal queries on all branches.
The policy itself may be unbounded and need not halt on every reply stream. -/
def ObservablePolicy (allowed : X → Prop) (P : Ω → Policy X A H) (h : Ω → H) : Prop :=
  Measurable (fun z : Ω × List A => decision (P z.1) (h z.1) z.2) ∧
  ∀ ω l x, decision (P ω) (h ω) l = .inl x → allowed x

theorem Plan.Joint.policy [Inhabited X] [Inhabited A] {p : Ω → Plan allowed A X}
    (hp : Joint p) : ObservablePolicy allowed (fun _ => Plan.policy) p := by
  simp only [ObservablePolicy,decision_eq]
  exact ⟨hp.action,fun ω l _ => (p ω).legal l⟩

end Feasibility.Free
