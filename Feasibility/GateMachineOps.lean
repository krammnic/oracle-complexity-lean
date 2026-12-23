import Feasibility.GateMachine

/-!
# A deterministic word machine with bounded discrete outcomes

The control selects addresses without inspecting the scalar store.
A scalar reads a fixed number of words and produces one real and one
bounded outcome. The outcome may change the control and the routing of
the store. On a query the normal and offset are available as new words.
Any old contents, including precomputed constants, are allowed at entry.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open FixedReplay BlockWitness Gate

structure ScalarOp (a b : ℕ) (K A ι : Type) where
  src : Fin a → A
  eval : (Fin a → ℝ) → Fin b × ℝ
  tag : Fin b → ι
  next : Fin b → K
  route : Fin b → A → Option A

structure QueryOp (n : ℕ) (K A : Type) where
  src : Fin n → A
  next : K
  route : A → A ⊕ Option (Fin n)
  member : K
  keep : A → A

inductive Instruction (n a b : ℕ) (K A ι : Type) where
  | scalar (o : ScalarOp a b K A ι)
  | ask (o : QueryOp n K A)
  | output (src : Fin n → A)
  | negative
  | invalid

structure WordMachine (n a b : ℕ) (K A ι : Type) where
  code : K → Instruction n a b K A ι

namespace WordMachine
variable {n a b u D m q : ℕ} {K A ι : Type}

abbrev State (K A : Type) := K × (A → ℝ)

def write {X : Type} (v : A → X) (r : A → Option A) (z : X) (i : A) :=
  Option.elim (r i) z v

def reply (c : Cut (Vec n)) : Option (Fin n) → ℝ
  | none => c.b
  | some i => c.a i

def load {X : Type} (v : A → X) (o : QueryOp n K A) (z : Option (Fin n) → X) : A → X :=
  Sum.elim v z ∘ o.route

def scalarNext (v : A → ℝ) (o : ScalarOp a b K A ι) : State K A :=
  let p := o.eval (v ∘ o.src)
  (o.next p.1,write v (o.route p.1) p.2)

def queryNext (v : A → ℝ) (o : QueryOp n K A) : Option (Cut (Vec n)) → State K A
  | some c => (o.next,load v o (reply c))
  | none => (o.member,v ∘ o.keep)

variable (M : WordMachine n a b K A ι)

def step (s : State K A) : Action (Vec n) (State K A) :=
  match M.code s.1 with
  | .scalar o => .scalar (scalarNext s.2 o)
  | .ask o => .ask (vec (s.2 ∘ o.src)) (queryNext s.2 o)
  | .output src => .output (vec (s.2 ∘ src))
  | .negative => .negative
  | .invalid => .invalid

/-- A branch of an instruction is one partial semialgebraic function.
The extra constant-zero operation only pads unused gate positions. -/
structure Library (lib : ι → Graph (Fin a) u D) : Prop where
  padding : ∃ i, ∀ x, (lib i).Valid x 0
  scalar : ∀ k o, M.code k = .scalar o → ∀ x j y,
    (lib (o.tag j)).Valid x y ↔ o.eval x = (j,y)

def Before (i : ℕ) (r : Ref n q m) := ∀ k, r = .inr (.inr k) → k.val < i

theorem Before.mono {i : ℕ} {r : Ref n q m} (h : Before i r) : Before (i+1) r :=
  fun k hk => Nat.lt_succ_of_lt (h k hk)

/-- The symbolic store only refers to already allocated scalar gates. -/
structure Frame (n q m a : ℕ) (K A ι : Type) where
  pc : K
  mem : A → Ref n q m
  stop : Bool
  num : ℕ
  len : ℕ
  lim : num ≤ m
  bound : len ≤ q
  ops : Fin m → ι
  args : Fin m → Fin a → Ref n q m
  pts : Fin q → Fin n → Ref n q m
  earlier : ∀ i j k, args i j = .inr (.inr k) → k < i
  memReady : ∀ i, Before num (mem i)
  argReady : ∀ i j, Before num (args i j)
  ptReady : ∀ i j, Before num (pts i j)

namespace Frame
abbrev CutSeq (n : ℕ) := ℕ → Cut (Vec n)
abbrev reads (C : CutSeq n) (y : Fin m → ℝ) : Ref n q m → ℝ :=
  Ref.read (fun i : Fin q => C i) y

variable (F : Frame n q m a K A ι) (C : CutSeq n) (W : ℕ → Vec n)
    (y : Fin m → ℝ) (lib : ι → Graph (Fin a) u D)

def state : State K A := (F.pc, reads C y ∘ F.mem)

structure Good : Prop where
  gates : ∀ i, (lib (F.ops i)).Valid (reads C y ∘ F.args i) (y i)
  queries : ∀ i : Fin q, i.val < F.len → W i = vec (reads C y ∘ F.pts i)

def initial (i : ι) (s : State K A) : Frame n q m a K A ι where
  pc := s.1
  mem := Sum.inl ∘ s.2
  stop := false
  num := 0
  len := 0
  lim := Nat.zero_le _
  bound := Nat.zero_le _
  ops := fun _ => i
  args := fun _ _ => .inl 0
  pts := fun _ _ => .inl 0
  earlier := by simp
  memReady := by simp [Before]
  argReady := by simp [Before]
  ptReady := by simp [Before]

def push (o : ScalarOp a b K A ι) (j : Fin b) (h : F.num < m) :
    Frame n q m a K A ι where
  pc := o.next j
  mem := write F.mem (o.route j) (.inr (.inr ⟨F.num,h⟩))
  stop := false
  num := F.num+1
  len := F.len
  lim := h
  bound := F.bound
  ops := Function.update F.ops ⟨F.num,h⟩ (o.tag j)
  args := Function.update F.args ⟨F.num,h⟩ (F.mem ∘ o.src)
  pts := F.pts
  earlier := by
    intro i t k
    by_cases hi : i = ⟨F.num,h⟩
    · subst i; rw [Function.update_self]; exact F.memReady _ _
    · rw [Function.update_of_ne hi]; exact F.earlier _ _ _
  memReady := by
    intro i
    unfold write
    cases o.route j i with
    | none => simp [Before]
    | some v => exact (F.memReady v).mono
  argReady := by
    intro i t
    by_cases hi : i = ⟨F.num,h⟩
    · subst i; rw [Function.update_self]; exact (F.memReady _).mono
    · rw [Function.update_of_ne hi]; exact (F.argReady _ _).mono
  ptReady i t := (F.ptReady i t).mono

def append (pc : K) (mem : A → Ref n q m) (ready : ∀ i, Before F.num (mem i))
    (src : Fin n → A) (done : Bool) (h : F.len < q) : Frame n q m a K A ι :=
  { F with
    pc := pc
    mem := mem
    memReady := ready
    stop := done
    len := F.len+1
    bound := h
    pts := Function.update F.pts ⟨F.len,h⟩ (F.mem ∘ src)
    ptReady := by
      intro i t
      by_cases hi : i = ⟨F.len,h⟩
      · subst i; rw [Function.update_self]; exact F.memReady _
      · rw [Function.update_of_ne hi]; exact F.ptReady _ _ }

def ask (o : QueryOp n K A) (h : F.len < q) : Frame n q m a K A ι :=
  F.append o.next (load F.mem o (fun l => .inr (.inl (⟨F.len,h⟩,l)))) (by
    intro i
    simp only [load, Function.comp_apply]
    cases o.route i with
    | inl k => exact F.memReady _
    | inr k => simp [Before]) o.src false h

def output (src : Fin n → A) (h : F.len < q) : Frame n q m a K A ι :=
  F.append F.pc F.mem F.memReady src true h

end Frame
end WordMachine
end Feasibility.Survivors.Trial
