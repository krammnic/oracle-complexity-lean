import Feasibility.FreeOraclesAccess
import Feasibility.SimulationClass
import Feasibility.Separation

/-! # Decision trees and the execution semantics of the query lower bounds

The same tree is fixed before the input is revealed. At each internal
node the query carries its domain proof. The actual count increments only
when following a reply edge. Each terminal node supplies the output.
-/
noncomputable section
namespace Feasibility.Free
open Disclosure.Simulation MeasureTheory

inductive Plan {X : Type} (allowed : X → Prop) (A Y : Type) where
  | leaf (y : Y)
  | ask (q : X) (hq : allowed q) (next : A → Plan allowed A Y)

variable {X A Y : Type} {allowed : X → Prop} {k : (X → A) → Y × ℕ}

def Plan.eval (F : X → A) : Plan allowed A Y → Y × ℕ
  | .leaf y => (y,0)
  | .ask q _ next => let p := (next (F q)).eval F; (p.1,p.2+1)

theorem Access.plan (h : Access allowed k) : ∃ t : Plan allowed A Y, ∀ F, t.eval F = k F := by
  induction h with
  | done y => exact ⟨.leaf y, fun _ => rfl⟩
  | ask q hq tail _ ih =>
    choose t ht using ih
    refine ⟨.ask q hq t,?_⟩
    intro F
    simp only [Plan.eval,ht]

namespace Plan

def policy : Policy X A (Plan allowed A X) where
  point
    | .leaf x => x
    | .ask q _ _ => q
  finish
    | .leaf _ => true
    | .ask _ _ _ => false
  step t a := match t with
    | .leaf x => .leaf x
    | .ask _ _ next => next a

variable {m S : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem outcome (O : Oracle m S X A) (θ : World m S) (t : Plan allowed A X) :
    Outcome O policy θ t (Disclosure.Visit.bit (O.good θ (t.eval (O.reply θ)).1))
      (t.eval (O.reply θ)).2 := by
  induction t with
  | leaf x =>
    simp only [eval,Nat.cast_zero]
    exact Outcome.output (O:=O) (θ:=θ) (P:=policy) (h:=Plan.leaf (allowed:=allowed) x) rfl
  | ask q hq next ih =>
    simp only [eval,Nat.cast_add,Nat.cast_one]
    exact Outcome.query rfl (ih _)

theorem per_input (ν : Measure Ω) [IsProbabilityMeasure ν] {Q : ℝ} (t : Plan allowed A X)
    (O : Oracle m S X A) (θ : World m S) (hg : O.good θ (t.eval (O.reply θ)).1)
    (hc : ((t.eval (O.reply θ)).2 : ℝ) ≤ Q) :
    PerInput ν (fun _ => policy) (fun _ => t) Q O θ := by
  refine ⟨Set.univ,fun _ => ((t.eval (O.reply θ)).2 : ℝ),
    MeasurableSet.univ,integrable_const _,?_,?_,?_⟩
  · norm_num
  · simpa using hc
  · apply Filter.Eventually.of_forall
    intro ω
    simpa [Disclosure.Visit.bit,hg] using outcome O θ t

def action : Plan allowed A Y → List A → X ⊕ Y
  | .leaf y, _ => .inr y
  | .ask q _ _, [] => .inl q
  | .ask _ _ next, a :: l => (next a).action l

def program (t : Plan allowed (Option X) (Option X)) : Separation.Program X :=
  fun l => t.action l.reverse

/-- History is stored most recent reply first by Separation.Program. -/
theorem wins_aux (t : Plan allowed (Option X) (Option X)) (F : X → Option X)
    (p : Separation.Program X) (h : List (Option X))
    (hh : ∀ l, p (l ++ h) = t.action l.reverse)
    (hg : ∃ x, (t.eval F).1 = some x ∧ F x = none) :
    Separation.Wins F p h (t.eval F).2 := by
  induction t generalizing h with
  | leaf y =>
    obtain ⟨x,he,hx⟩ := hg
    apply Separation.Wins.output _ hx
    simpa [action,show y = some x from he] using hh []
  | ask q hq next ih =>
    apply Separation.Wins.query (x:=q)
    · simpa [action] using hh []
    · apply ih (F q) _ _ hg
      intro l
      simpa [action] using hh (l ++ [F q])

theorem wins (t : Plan allowed (Option X) (Option X)) (F : X → Option X)
    (hg : ∃ x, (t.eval F).1 = some x ∧ F x = none) :
    Separation.Wins F t.program [] (t.eval F).2 :=
  wins_aux t F t.program [] (by simp [program]) hg

end Plan
end Feasibility.Free
