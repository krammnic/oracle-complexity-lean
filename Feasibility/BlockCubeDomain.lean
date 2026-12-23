import Feasibility.WordLower

/-!
# Partial scalar operations with specified semialgebraic domains

A domain is a Boolean condition on polynomial signs in the arguments.
An off-domain call gets a separate outcome, scalar zero and an unchanged
store. Its control target can be the invalid terminal state. This adds
one test per graph and one possible outcome, uniformly over the library.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Gate Polynomial

variable {a b m D : ℕ} {ι K A : Type}

/-- Graphs for each outcome, plus the specified domain of the operation. -/
structure PartialOp (a b m D : ℕ) where
  eval : (Fin a → ℝ) → Option (Fin b × ℝ)
  graph : Fin b → Graph (Fin a) m D
  valid : ∀ x j y, (graph j).Valid x y ↔ eval x = some (j,y)
  tests : Fin m → MvPolynomial (Fin a) ℝ
  degree : ∀ i, (tests i).totalDegree ≤ D
  domain : (Fin m → Fin 3) → Prop
  defined : ∀ x, domain (fun i => sign (MvPolynomial.eval x (tests i))) ↔ eval x ≠ none

namespace PartialOp
variable (F : PartialOp a b m D) (hD : 2 ≤ D)

def testsFor (G : Gate.Test (Fin a)) (P : Fin m → Gate.Test (Fin a)) :
    Fin (m+1) → Gate.Test (Fin a) := Fin.cases G P

def outside (s : Fin (m+1) → Fin 3) := s 0 = 1 ∧ ¬ F.domain (s ∘ Fin.succ)

def offTests : Fin (m+1) → Gate.Test (Fin a) :=
  testsFor (X - C 0) (fun i => C (F.tests i))

theorem off_iff (x : Fin a → ℝ) (z : ℝ) :
    F.outside (fun i => sign ((atInput (F.offTests i) x).eval z)) ↔
      z = 0 ∧ F.eval x = none := by
  simp only [outside,offTests,testsFor,Fin.cases_zero,Function.comp_def,Fin.cases_succ,
    atInput,map_sub,map_X,map_C,map_zero,eval_sub,eval_X,eval_C,sub_zero,F.defined,ne_eq,not_not]
  rw [sign_iff]
  simp [strictTest,zeroTest,show (1:Fin 3) ≠ 0 by decide]

def fallback : Graph (Fin a) (m+1) D where
  tests := F.offTests
  bounded i := by
    cases i using Fin.cases with
    | zero => exact Basic.assign_degree _ (by simp) hD
    | succ i => exact Basic.guard_degree _ (F.degree i)
  accepts := F.outside
  unique x z y hz hy := ((F.off_iff x y).mp hy).1.trans ((F.off_iff x z).mp hz).1.symm

def pad (G : Graph (Fin a) m D) : Graph (Fin a) (m+1) D where
  tests := testsFor (X - C 0) G.tests
  bounded i := by
    cases i using Fin.cases with
    | zero => exact Basic.assign_degree _ (by simp) hD
    | succ i => exact G.bounded i
  accepts s := G.accepts (s ∘ Fin.succ)
  unique x z y hz hy := by
    simp only [testsFor,Function.comp_def,Fin.cases_succ] at hz hy
    exact G.unique x z y hz hy

def tags (j : Fin (b+1)) : Graph (Fin a) (m+1) D :=
  Fin.cases (F.fallback hD) (fun i => pad hD (F.graph i)) j

def total (x : Fin a → ℝ) : Fin (b+1) × ℝ :=
  match F.eval x with
  | none => (0,0)
  | some (j,y) => (j.succ,y)

theorem semantic (x : Fin a → ℝ) (j : Fin (b+1)) (y : ℝ) :
    (F.tags hD j).Valid x y ↔ F.total x = (j,y) := by
  cases j using Fin.cases with
  | zero =>
    change F.outside (fun i => sign ((atInput (F.offTests i) x).eval y)) ↔ _
    rw [F.off_iff,total]
    rcases h : F.eval x with _|⟨k,z⟩ <;> simp [eq_comm,Prod.ext_iff]
  | succ i =>
    have he : (F.tags hD i.succ).Valid x y ↔ (F.graph i).Valid x y := by
      simp only [tags,Fin.cases_succ,pad,Graph.Valid,testsFor,Function.comp_def]
    rw [he,F.valid,total]
    rcases h : F.eval x with _|⟨k,z⟩ <;> simp [eq_comm,Prod.ext_iff]

variable (lib : ι → PartialOp a b m D)

def library (j : ι × Fin (b+1)) := (lib j.1).tags hD j.2

def instruction (op : ι) (src : Fin a → A) (target : Fin b → K)
    (route : Fin b → A → Option A) (bad : K) : ScalarOp a (b+1) K A (ι × Fin (b+1)) where
  src := src
  eval := (lib op).total
  tag j := (op,j)
  next := Fin.cases bad target
  route := Fin.cases some route

theorem instruction_valid (op : ι) (src : Fin a → A) (target : Fin b → K)
    (route : Fin b → A → Option A) (bad : K) (x : Fin a → ℝ) (j : Fin (b+1)) (y : ℝ) :
    let o := instruction lib op src target route bad
    (library hD lib (o.tag j)).Valid x y ↔ o.eval x = (j,y) :=
  (lib op).semantic hD x j y

theorem instruction_step (op : ι) (src : Fin a → A) (target : Fin b → K)
    (route : Fin b → A → Option A) (bad : K) (v : A → ℝ) :
    WordMachine.scalarNext v (instruction lib op src target route bad) =
      match (lib op).eval (v ∘ src) with
      | none => (bad,v)
      | some (j,y) => (target j,WordMachine.write v (route j) y) := by
  simp only [WordMachine.scalarNext,instruction,total]
  rcases (lib op).eval (v ∘ src) with _|⟨i,y⟩ <;> rfl

variable {n : ℕ}

inductive Command (n a b : ℕ) (K A ι : Type) where
  | scalar (op : ι) (src : Fin a → A) (target : Fin b → K) (route : Fin b → A → Option A)
  | ask (o : QueryOp n K A)
  | output (src : Fin n → A)
  | negative
  | invalid

def machine (code : K → Command n a b K A ι) :
    WordMachine n a (b+1) (Option K) A (ι × Fin (b+1)) where
  code k := match k with
    | none => .invalid
    | some j => match code j with
      | .scalar op src target route => .scalar (instruction lib op src (some ∘ target) route none)
      | .ask o => .ask ⟨o.src,some o.next,o.route,some o.member,o.keep⟩
      | .output src => .output src
      | .negative => .negative
      | .invalid => .invalid

theorem recognized (code : K → Command n a b K A ι) :
    (machine lib code).Recognized (library hD lib) := by
  intro k o ho
  cases k with
  | none => contradiction
  | some k =>
    simp only [machine] at ho
    cases hk : code k with
    | scalar op src target route =>
      rw [hk] at ho
      cases ho
      exact instruction_valid hD lib _ _ _ _ _
    | _ => rw [hk] at ho; contradiction

theorem scalar_step (code : K → Command n a b K A ι)
    {k : K} {op : ι} {src : Fin a → A} {target : Fin b → K}
    {route : Fin b → A → Option A} (hk : code k = .scalar op src target route)
    (v : A → ℝ) :
    (machine lib code).step (some k,v) =
      .scalar (match (lib op).eval (v ∘ src) with
        | none => (none,v)
        | some (j,y) => (some (target j),WordMachine.write v (route j) y)) := by
  simp only [WordMachine.step,machine,hk,instruction_step]
  rcases (lib op).eval (v ∘ src) with _|⟨i,y⟩ <;> rfl

theorem invalid_step (code : K → Command n a b K A ι) (v : A → ℝ) :
    (machine lib code).step (none,v) = .invalid := rfl

end PartialOp
end Feasibility.Survivors.Trial
