import Feasibility.BlockCubeReplay

/-!
# A finite trace with a possible last output rejection

A trace stores the query points and replies in the order of occurrence.
The two stopping budgets are separate. Rejecting an attempted output
uses one more slot of the trace, but does not increment the call counter.
This extra slot is needed only if the call budget has not been reached.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open FixedReplay

variable {X S : Type*} {step : S → Action X S} {start s t : S}
  {a f m q l : ℕ} {W W' : ℕ → X} {C C' : ℕ → Cut X} {U : Table X}

inductive Trace (step : S → Action X S) (start : S) (W : ℕ → X) (C : ℕ → Cut X) :
    S → ℕ → ℕ → Prop
  | empty : Trace step start W C start 0 0
  | scalar {s t a f} : Trace step start W C s a f → step s = .scalar t →
    Trace step start W C t (a+1) f
  | ask {s k a f} : Trace step start W C s a f → step s = .ask (W f) k →
    Trace step start W C (k (some (C f))) a (f+1)

def Matches (U : Table X) (W : ℕ → X) (C : ℕ → Cut X) (l : ℕ) :=
  ∀ i < l, U (W i) = some (C i)

def Finished (step : S → Action X S) (start : S) (m q : ℕ) (W : ℕ → X) (C : ℕ → Cut X)
    (l : ℕ) :=
  ∃ t a f, Trace step start W C t a f ∧ a ≤ m ∧ f ≤ q ∧
    ((l = f ∧ (a = m ∨ f = q ∨ step t = .negative ∨ step t = .invalid)) ∨
      (l = f+1 ∧ step t = .output (W f)))

theorem Trace.congr (ht : Trace step start W C t a f) (hw : ∀ i < f, W' i = W i)
    (hc : ∀ i < f, C' i = C i) : Trace step start W' C' t a f := by
  induction ht with
  | empty => exact .empty
  | scalar _ he ih => exact .scalar (ih hw hc) he
  | @ask s k a f _ he ih =>
    rw [← hc f (Nat.lt_succ_self _)]
    rw [← hw f (Nat.lt_succ_self _)] at he
    exact .ask (ih (fun i hi => hw i (by omega)) (fun i hi => hc i (by omega))) he

theorem Trace.recorded (ht : Trace step start W C t a f) (hm : Matches U W C f) :
    Recorded step U start t a f := by
  induction ht with
  | empty => exact .empty
  | scalar _ he ih => exact .scalar (ih hm) he
  | @ask s k a f _ he ih =>
    exact .ask (ih fun i hi => hm i (by omega)) he (hm f (Nat.lt_succ_self _))

theorem Trace.extend (ht : Trace step start W C t a f) (hm : Matches U W C f)
    {w : X} {c : Cut X} (hw : U w = some c) :
    ∃ W' C', Trace step start W' C' t a f ∧ W' f = w ∧ C' f = c ∧ Matches U W' C' (f+1) := by
  refine ⟨fun i => if i = f then w else W i,fun i => if i = f then c else C i,
    ht.congr (fun i hi => if_neg hi.ne) (fun i hi => if_neg hi.ne),if_pos rfl,if_pos rfl,?_⟩
  intro i hi
  by_cases he : i = f
  · simpa only [if_pos he] using hw
  · simpa only [if_neg he] using hm i (by omega)

theorem trace_of_recorded [Inhabited X] (hr : Recorded step U start t a f) :
    ∃ W C, Trace step start W C t a f ∧ Matches U W C f := by
  induction hr with
  | empty => exact ⟨fun _ => default, fun _ => ⟨default,0⟩,.empty,fun i hi => by omega⟩
  | scalar _ he ih =>
    obtain ⟨W,C,ht,hm⟩ := ih
    exact ⟨W,C,.scalar ht he,hm⟩
  | @ask s w k a f c _ he hw ih =>
    obtain ⟨W,C,ht,hm⟩ := ih
    obtain ⟨W',C',ht',hw',hc',hm'⟩ := ht.extend hm hw
    rw [← hw'] at he
    rw [← hc']
    exact ⟨W',C',.ask ht' he,hm'⟩

theorem Finished.recorded (ht : Finished step start m q W C l) (hm : Matches U W C l) :
    ∃ t a f, Recorded step U start t a f ∧ a ≤ m ∧ f ≤ q ∧
      (Failed U (step t) ∨ a = m ∨ f = q) := by
  obtain ⟨t,a,f,hr,ha,hf,he⟩ := ht
  have hl : f ≤ l := by rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  refine ⟨t,a,f,hr.recorded (fun i hi => hm i (hi.trans_le hl)),ha,hf,?_⟩
  rcases he with ⟨_,h | h | h | h⟩ | ⟨rfl,h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl (by rw [h]; trivial)
  · exact .inl (by rw [h]; trivial)
  · left
    rw [h]
    exact ⟨_,hm f (Nat.lt_succ_self _)⟩

theorem finished_of_recorded [Inhabited X] (hr : Recorded step U start t a f) (ha : a ≤ m)
    (hf : f ≤ q) (hstop : Failed U (step t) ∨ a = m ∨ f = q) :
    ∃ W C l, l ≤ q ∧ Finished step start m q W C l ∧ Matches U W C l := by
  obtain ⟨W,C,ht,hm⟩ := trace_of_recorded hr
  by_cases h : a = m ∨ f = q ∨ step t = .negative ∨ step t = .invalid
  · exact ⟨W,C,f,hf,⟨t,a,f,ht,ha,hf,.inl ⟨rfl,h⟩⟩,hm⟩
  push_neg at h
  have hs := hstop.resolve_right (by tauto)
  cases he : step t with
  | output w =>
    rw [he] at hs
    obtain ⟨c,hc⟩ := hs
    obtain ⟨W',C',ht',hw',_,hm'⟩ := ht.extend hm hc
    rw [← hw'] at he
    exact ⟨W',C',f+1,by omega,⟨t,a,f,ht',ha,hf,.inr ⟨rfl,he⟩⟩,hm'⟩
  | negative => exact (h.2.2.1 he).elim
  | invalid => exact (h.2.2.2 he).elim
  | scalar _ => rw [he] at hs; exact hs.elim
  | ask _ _ => rw [he] at hs; exact hs.elim

end Feasibility.Survivors.Trial
