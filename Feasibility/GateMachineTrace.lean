import Feasibility.GateMachineStep

/-! # Every concrete trace has a symbolic execution with the same queries -/
noncomputable section
namespace Feasibility.Survivors.Trial.WordMachine
open FixedReplay BlockWitness Gate
variable {n a b u D m q : ℕ} {K A ι : Type}
    {lib : ι → Graph (Fin a) u D} {M : WordMachine n a b K A ι}
    {F : Frame n q m a K A ι} {start s t : State K A}
    {W : ℕ → Vec n} {C : Frame.CutSeq n} {i : ι}

theorem step_scalar (hs : M.step s = .scalar t) :
    ∃ o, M.code s.1 = .scalar o ∧ scalarNext s.2 o = t := by
  cases h : M.code s.1 <;> simp only [step,h,Action.scalar.injEq,reduceCtorEq] at hs
  exact ⟨_,rfl,hs⟩

theorem step_ask {w : Vec n} {k : Option (Cut (Vec n)) → State K A}
    (hs : M.step s = .ask w k) :
    ∃ o, M.code s.1 = .ask o ∧ vec (s.2 ∘ o.src) = w ∧ queryNext s.2 o = k := by
  cases h : M.code s.1 <;> simp only [step,h,Action.ask.injEq,reduceCtorEq] at hs
  exact ⟨_,rfl,hs⟩

theorem step_output {w : Vec n} (hs : M.step s = .output w) :
    ∃ src, M.code s.1 = .output src ∧ vec (s.2 ∘ src) = w := by
  cases h : M.code s.1 <;> simp only [step,h,Action.output.injEq,reduceCtorEq] at hs
  exact ⟨_,rfl,hs⟩

theorem pad {l r : ℕ} (hle : l ≤ r) (e : Fin l → Event b)
    (he : M.execute i start e = some F) :
    ∃ e' : Fin r → Event b, M.execute i start e' = some F := by
  induction r,hle using Nat.le_induction with
  | base => exact ⟨e,he⟩
  | succ k _ ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨Fin.snoc v idle,?_⟩
    rw [execute_snoc,hv]
    rfl

theorem generated (hl : M.Library lib) (hi : ∀ x, (lib i).Valid x 0)
    {k f : ℕ} (ht : Trace M.step start W C t k f) (hk : k ≤ m) (hf : f ≤ q) :
    ∃ (e : Fin (k+f) → Event b) (F : Frame n q m a K A ι) (y : Fin m → ℝ),
      M.execute i start e = some F ∧ F.stop = false ∧ F.num = k ∧ F.len = f ∧
      F.state C y = t ∧ F.Good C W y lib := by
  induction ht with
  | empty =>
    exact ⟨Fin.elim0,Frame.initial i start,0,by rw [execute],rfl,rfl,rfl,rfl,
      ⟨fun _ => hi _, fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
  | @scalar s t k f _ hs ih =>
    obtain ⟨e,F,y,he,hs₀,hk',hf',rfl,hg⟩ := ih (by omega) hf
    obtain ⟨o,ho,rfl⟩ := step_scalar hs
    change M.code F.pc = _ at ho
    have h : F.num < m := by omega
    obtain ⟨j,z,hz,hz'⟩ := hg.push hl ho h
    rw [Nat.succ_add]
    refine ⟨Fin.snoc e (scalar j),F.push o j h,z,?_,rfl,congrArg Nat.succ hk',hf',hz',hz⟩
    rw [execute_snoc,he,Option.some_bind]
    simp only [advance,scalar,hs₀,Bool.false_eq_true,if_false,ho,dif_pos h]
  | @ask s k t f _ hs ih =>
    obtain ⟨e,F,y,he,hs₀,hk',hf',rfl,hg⟩ := ih hk (by omega)
    obtain ⟨o,ho,hw,rfl⟩ := step_ask hs
    change M.code F.pc = _ at ho
    have h : F.len < q := by omega
    refine ⟨Fin.snoc e query,F.ask o h,y,?_,rfl,hk',congrArg Nat.succ hf',?_,?_⟩
    · rw [execute_snoc,he,Option.some_bind]
      simp only [advance,query,hs₀,Bool.false_eq_true,if_false,ho,dif_pos h]
    · rw [Frame.state_ask,hf']
    · exact hg.append (by rw [hf']; exact hw.symm)

end Feasibility.Survivors.Trial.WordMachine
