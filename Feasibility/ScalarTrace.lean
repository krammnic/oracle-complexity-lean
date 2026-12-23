import Feasibility.FixedReplay
import Feasibility.Edges

/-! # From scalar machines to adaptive policies on whole halfspaces
This simulation makes no restriction on the power of a scalar step.
The policy receives both the normal and the offset. It stops charging
at the first successful membership test, including the final output.
-/
noncomputable section
namespace Feasibility.ScalarTrace
open FixedReplay Edges
variable {X S : Type*} {step : S → Action X S} {O : Table X}

/-- Advance over a finite sequence of internal transitions. -/
inductive Visible (step : S → Action X S) : S → Action X S → Prop
  | scalar {s t a} : step s = .scalar t → Visible step t a → Visible step s a
  | query {s x k} : step s = .ask x k → Visible step s (.ask x k)
  | output {s y} : step s = .output y → Visible step s (.output y)

theorem Visible.unique {s : S} {a b : Action X S} (ha : Visible step s a)
    (hb : Visible step s b) : a = b := by
  induction ha generalizing b with
  | scalar he _ ih =>
    cases hb with
    | scalar hf hh => rw [he] at hf; cases hf; exact ih hh
    | query hf | output hf => rw [he] at hf; contradiction
  | query he | output he =>
    cases hb with
    | scalar hf _ => rw [he] at hf; contradiction
    | query hf | output hf => exact he.symm.trans hf

open Classical in
def next (step : S → Action X S) (s : S) :=
  if h : ∃ a, Visible step s a then Classical.choose h else .invalid

theorem Visible.next_eq {s : S} {a : Action X S} (h : Visible step s a) :
    next step s = a := by
  rw [next,dif_pos (show ∃ a, Visible step s a from ⟨_,h⟩)]
  exact Visible.unique (Classical.choose_spec _) h

/-- All rejected queries receive the full pair of real data. -/
def encode (c : Cut X) : X × ℝ := (c.a,c.b)
def oracle (O : Table X) (x : X × ℝ) := (O x.1).map encode

def recover (step : S → Action X S) (s : S) : List (X × ℝ) → S
  | [] => s
  | c :: h =>
    let t := recover step s h
    match next step t with
    | .ask _ k => k (some ⟨c.1,c.2⟩)
    | _ => t

variable [Zero X]

def policy (step : S → Action X S) (s : S) : Policy (X × ℝ) :=
  fun l => match next step (recover step s l) with
    | .ask x _ => (x,0)
    | .output y => (y,0)
    | _ => (0,0)

inductive Success (step : S → Action X S) (O : Table X) : S → ℕ → Prop
  | scalar {s t q} : step s = .scalar t → Success step O t q → Success step O s q
  | query {s w k q} : step s = .ask w k → Success step O (k (O w)) q →
       Success step O s (q+1)
  | output {s y} : step s = .output y → O y = none → Success step O s 0

omit [Zero X] in
theorem run_tail (s : S) (i : ℕ) :
    run step O s (i+1) =
      let f := advance step O s
      let g := run step O f.1 i
      (g.1, f.2.1+g.2.1, f.2.2+g.2.2) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run,ih]
    simp only [run, Nat.add_assoc]

omit [Zero X] in
theorem success_of_output (s : S) (i : ℕ) (y : X)
    (he : step (run step O s i).1 = .output y) (hy : O y = none) :
    Success step O s (run step O s i).2.2 := by
  induction i generalizing s with
  | zero => exact .output he hy
  | succ i ih =>
    rw [run_tail] at he ⊢
    cases ha : step s with
    | scalar t =>
      simp only [advance,ha,Nat.zero_add] at he ⊢
      exact .scalar ha (ih _ he)
    | ask x k =>
      simp only [advance,ha] at he ⊢
      rw [Nat.add_comm]
      exact .query ha (ih _ he)
    | output _ | invalid | negative =>
      simp only [advance,ha,Nat.zero_add] at he ⊢
      exact ih _ he

omit [Zero X] in
theorem Success.visible {s : S} {q : ℕ} (h : Success step O s q) :
    ∃ a, Visible step s a := by
  induction h with
  | scalar he _ ih => exact ⟨_,.scalar he ih.choose_spec⟩
  | query he _ _ => exact ⟨_,.query he⟩
  | output he _ => exact ⟨_,.output he⟩

theorem Success.hit {s : S} {q : ℕ} (h : Success step O s q)
    (start : S) (l : List (X × ℝ)) (hs : next step (recover step start l) = next step s) :
    Edges.hit (oracle O) (policy step start) l (q+1) := by
  induction h generalizing l with
  | scalar he h ih =>
    obtain ⟨a,ha⟩ := h.visible
    exact ih l (hs.trans ((Visible.scalar he ha).next_eq.trans ha.next_eq.symm))
  | @query s w k q he h ih =>
    have hv := hs.trans (Visible.query he).next_eq
    rw [Edges.hit,policy,hv]
    simp only [oracle]
    cases hw : O w with
    | none => exact True.intro
    | some c =>
      apply ih (encode c :: l)
      simp [recover,hv,encode,hw]
  | output he hy =>
    have hv := hs.trans (Visible.output he).next_eq
    simp [Edges.hit,policy,hv,oracle,hy]

theorem hit_of_output (s : S) (i : ℕ) (y : X)
    (he : step (run step O s i).1 = .output y) (hy : O y = none) :
    Edges.hit (oracle O) (policy step s) [] ((run step O s i).2.2 + 1) :=
  (success_of_output s i y he hy).hit s [] rfl

omit [Zero X] in
theorem hit_mono (o : X → Option X) (p : Policy X) (h : List X)
    {k l : ℕ} (hkl : k ≤ l) (hh : Edges.hit o p h k) : Edges.hit o p h l := by
  induction k generalizing h l with
  | zero => cases hh
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      cases he : o (p h) with
      | none => simp [Edges.hit,he]
      | some a =>
        simp only [Edges.hit,he] at hh ⊢
        exact ih _ (Nat.le_of_succ_le_succ hkl) hh

end Feasibility.ScalarTrace
