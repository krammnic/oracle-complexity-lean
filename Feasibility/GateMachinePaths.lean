import Feasibility.GateMachineTrace

/-!
# A bounded family of straight-line paths for any initial store

An event sequence encodes scalar outcomes and call positions, without
any dependence on the real contents of replies. A last output rejection
uses one of the available query slots, and every unused gate is padded.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.WordMachine
open FixedReplay BlockWitness Gate
variable {n a b u D m q : ℕ} {K A ι : Type}
    {lib : ι → Graph (Fin a) u D} {M : WordMachine n a b K A ι}
    {F : Frame n q m a K A ι} {start s : State K A}
    {W : ℕ → Vec n} {C : Frame.CutSeq n} {i : ι}

def halt (M : WordMachine n a b K A ι) (F : Frame n q m a K A ι) :=
  F.stop = true ∨ F.num = m ∨ F.len = q ∨
    M.code F.pc = .negative ∨ M.code F.pc = .invalid

theorem halt_iff (C : Frame.CutSeq n) (y : Fin m → ℝ) :
    M.halt F ↔ F.stop = true ∨ F.num = m ∨ F.len = q ∨
      M.step (F.state C y) = .negative ∨ M.step (F.state C y) = .invalid := by
  cases h : M.code F.pc <;> simp [halt,step,Frame.state,h]

theorem Sound.finished (hs : M.Sound lib start F) {y : Fin m → ℝ}
    (hf : F.Fits C W y lib) (he : M.halt F) :
    Finished M.step start m q W C F.len := by
  rw [halt_iff C y] at he
  by_cases h : F.stop = true
  · exact (hs C W y hf).2 h
  · have hr := (hs C W y hf).1 (Bool.eq_false_iff.mpr h)
    exact ⟨_,_,_,hr,F.lim,F.bound,.inl ⟨rfl,he.resolve_left h⟩⟩

theorem ends (hl : M.Library lib) (hi : ∀ x, (lib i).Valid x 0)
    {l : ℕ} (hle : l ≤ q) (hf : Finished M.step start m q W C l) :
    ∃ (e : Fin (m+q) → Event b) (F : Frame n q m a K A ι) (y : Fin m → ℝ),
      M.execute i start e = some F ∧ M.halt F ∧ F.len = l ∧ F.Good C W y lib := by
  obtain ⟨t,k,f,ht,hk,hf,hs⟩ := hf
  obtain ⟨e,F,y,he,hstop,hk',hf',rfl,hg⟩ := generated hl hi ht hk hf
  rcases hs with ⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨e',he'⟩ := pad (Nat.add_le_add hk hf) e he
    refine ⟨e',F,y,he',?_,hf',hg⟩
    rw [halt_iff C y,hk',hf']
    exact .inr h
  · obtain ⟨src,ho,hw⟩ := step_output h
    change M.code F.pc = _ at ho
    have hq : F.len < q := by omega
    have hu : M.execute i start (Fin.snoc e output) = some (F.output src hq) := by
      rw [execute_snoc,he,Option.some_bind]
      simp only [advance,output,hstop,Bool.false_eq_true,if_false,ho,dif_pos hq]
    obtain ⟨e',he'⟩ := pad (show k+f+1 ≤ m+q by omega) (Fin.snoc e output) hu
    exact ⟨e',_,y,he',.inl rfl,congrArg Nat.succ hf',hg.append (by rw [hf']; exact hw.symm)⟩

def Frame.path (F : Frame n q m a K A ι) (ok : Prop) : Path n q m a ι :=
  ⟨F.ops,F.args,F.earlier,F.len,F.bound,F.pts,ok⟩

def extract (M : WordMachine n a b K A ι) (i : ι) (start : State K A)
    (e : Fin (m+q) → Event b) : Path n q m a ι :=
  match M.execute (m:=m) (q:=q) i start e with
  | some F => F.path (M.halt F)
  | none => (Frame.initial i start).path False

def decode (b m q : ℕ) : Fin ((b+3)^(m+q)) ≃ (Fin (m+q) → Event b) :=
  Fintype.equivOfCardEq (by simp [Event,Fintype.card_fun,add_assoc])

/-- All paths depend only on the starting state, the budgets and the
machine. The equivalence holds for every forced sequence of replies,
including the slots used for rejecting a terminal output. -/
theorem paths (M : WordMachine n a b K A ι) (lib : ι → Graph (Fin a) u D)
    (hl : M.Library lib) (start : State K A) (m q : ℕ) :
    ∃ P : Fin ((b+3)^(m+q)) → Path n q m a ι, RealizesPaths P lib M.step start := by
  obtain ⟨i,hi⟩ := hl.padding
  refine ⟨fun j => M.extract i start (decode b m q j),?_⟩
  intro C W l hle
  constructor
  · intro ht
    obtain ⟨e,F,y,he,h₁,h₂,h₃⟩ := ends hl hi hle ht
    refine ⟨(decode b m q).symm e,y,?_⟩
    simp only [Equiv.apply_symm_apply,extract,he]
    rw [← h₂]
    exact ⟨h₁,rfl,h₃.gates,h₃.queries⟩
  · rintro ⟨j,y,hp⟩
    cases he : M.execute (m:=m) (q:=q) i start (decode b m q j) with
    | none =>
      simp only [extract,he] at hp
      exact False.elim hp.1
    | some F =>
      simp only [extract,he] at hp
      obtain ⟨h₁,rfl,h₂,h₃⟩ := hp
      exact (sound hl he).finished (y := y) (Frame.Good.fits ⟨h₂,h₃⟩) h₁

end Feasibility.Survivors.Trial.WordMachine
