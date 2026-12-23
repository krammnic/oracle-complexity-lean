import Feasibility.GateMachineEval

/-!
# Tracing a sequence of discrete outcomes

The alphabet has one symbol per scalar outcome, plus query, output and
padding. On an incompatible instruction the sequence is discarded.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.WordMachine
open FixedReplay BlockWitness Gate
variable {n a b u D m q : ℕ} {K A ι : Type}
    {lib : ι → Graph (Fin a) u D}
    {F G : Frame n q m a K A ι} {start : State K A}

abbrev Event (b : ℕ) := Fin b ⊕ Unit ⊕ Unit ⊕ Unit
def scalar (j : Fin b) : Event b := .inl j
def query : Event b := .inr (.inl ())
def output : Event b := .inr (.inr (.inl ()))
def idle : Event b := .inr (.inr (.inr ()))

variable (M : WordMachine n a b K A ι)

def advance (F : Frame n q m a K A ι) (e : Event b) : Option (Frame n q m a K A ι) :=
  match e with
  | .inl j => if F.stop then none else
    match M.code F.pc with
    | .scalar o => if h : F.num < m then some (F.push o j h) else none
    | _ => none
  | .inr (.inl _) => if F.stop then none else
    match M.code F.pc with
    | .ask o => if h : F.len < q then some (F.ask o h) else none
    | _ => none
  | .inr (.inr (.inl _)) => if F.stop then none else
    match M.code F.pc with
    | .output src => if h : F.len < q then some (F.output src h) else none
    | _ => none
  | .inr (.inr (.inr _)) => some F

def Sound (lib : ι → Graph (Fin a) u D) (start : State K A) (F : Frame n q m a K A ι) :=
  ∀ C W y, F.Fits C W y lib →
    (F.stop = false → Trace M.step start W C (F.state C y) F.num F.len) ∧
    (F.stop = true → Finished M.step start m q W C F.len)

variable {M}

theorem sound_advance (hl : M.Library lib) (hf : M.Sound lib start F) (e : Event b)
    (he : M.advance F e = some G) : M.Sound lib start G := by
  rcases e with j|(_|(_|_))
  · cases hs : F.stop <;> simp only [advance,hs,Bool.false_eq_true,if_false,if_true] at he
    · cases hh : M.code F.pc <;> simp only [hh,reduceCtorEq] at he
      case scalar o =>
        split at he <;> simp only [Option.some.injEq,reduceCtorEq] at he
        case isTrue h =>
          subst G
          intro C W y hg
          obtain ⟨h₁,h₂⟩ := hg.push hl hh
          have hr := (hf C W y h₁).1 hs
          refine ⟨fun _ => ?_,by simp [Frame.push]⟩
          rw [h₂]
          exact hr.scalar (by simp only [step,Frame.state,hh])
    · contradiction
  · cases hs : F.stop <;> simp only [advance,hs,Bool.false_eq_true,if_false,if_true] at he
    · cases hh : M.code F.pc <;> simp only [hh,reduceCtorEq] at he
      case ask o =>
        split at he <;> simp only [Option.some.injEq,reduceCtorEq] at he
        case isTrue h =>
          subst G
          intro C W y hg
          unfold Frame.ask at hg
          obtain ⟨h₁,h₂⟩ := hg.append
          have hr := (hf C W y h₁).1 hs
          refine ⟨fun _ => ?_,by simp [Frame.ask,Frame.append]⟩
          rw [Frame.state_ask]
          exact hr.ask (k := queryNext (F.state C y).2 o)
            (by rw [h₂]; simp only [step,Frame.state,hh])
    · contradiction
  · cases hs : F.stop <;> simp only [advance,hs,Bool.false_eq_true,if_false,if_true] at he
    · cases hh : M.code F.pc <;> simp only [hh,reduceCtorEq] at he
      case output src =>
        split at he <;> simp only [Option.some.injEq,reduceCtorEq] at he
        case isTrue h =>
          subst G
          intro C W y hg
          unfold Frame.output at hg
          obtain ⟨h₁,h₂⟩ := hg.append
          have hr := (hf C W y h₁).1 hs
          exact ⟨by simp [Frame.output,Frame.append],fun _ =>
            ⟨_,_,_,hr,F.lim,F.bound,.inr ⟨rfl,by rw [h₂]; simp only [step,Frame.state,hh]⟩⟩⟩
    · contradiction
  · exact Option.some.inj he ▸ hf

def execute (M : WordMachine n a b K A ι) (i : ι) (start : State K A) :
    {t : ℕ} → (Fin t → Event b) → Option (Frame n q m a K A ι)
  | 0, _ => some (Frame.initial i start)
  | t+1, e => (execute M i start (Fin.init e)).bind (fun f => M.advance f (e (Fin.last t)))

theorem execute_snoc (M : WordMachine n a b K A ι) (i : ι) (start : State K A)
    {t : ℕ} (e : Fin t → Event b) (s : Event b) :
    M.execute (m:=m) (q:=q) i start (Fin.snoc e s) =
      (M.execute i start e).bind (fun f => M.advance f s) := by
  rw [execute,Fin.init_snoc,Fin.snoc_last]

theorem sound (hl : M.Library lib) {t : ℕ} {e : Fin t → Event b} {i : ι}
    (he : M.execute i start e = some F) : M.Sound lib start F := by
  induction t generalizing F with
  | zero =>
    rw [execute,Option.some.injEq] at he
    subst F
    intro C W y _
    exact ⟨fun _ => Trace.empty,by simp [Frame.initial]⟩
  | succ t ih =>
    rw [execute] at he
    cases h : M.execute (q := q) (m := m) i start (Fin.init e) with
    | none => simp [h] at he
    | some g =>
      rw [h,Option.some_bind] at he
      exact sound_advance hl (ih h) _ he

end Feasibility.Survivors.Trial.WordMachine
