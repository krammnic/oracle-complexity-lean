import Feasibility.GateMachineOps

/-! # Symbolic transitions and their actual scalar values -/
noncomputable section
namespace Feasibility.Survivors.Trial.WordMachine.Frame
open FixedReplay BlockWitness Gate
variable {n a b u D m q : ℕ} {K A ι : Type}
    {F : Frame n q m a K A ι} {C : CutSeq n} {W : ℕ → Vec n}
    {y : Fin m → ℝ} {lib : ι → Graph (Fin a) u D}
    {M : WordMachine n a b K A ι}

structure Fits (F : Frame n q m a K A ι) (C : CutSeq n) (W : ℕ → Vec n)
    (y : Fin m → ℝ) (lib : ι → Graph (Fin a) u D) : Prop where
  gates : ∀ i : Fin m, i.val < F.num → (lib (F.ops i)).Valid (reads C y ∘ F.args i) (y i)
  queries : ∀ i : Fin q, i.val < F.len → W i = vec (reads C y ∘ F.pts i)

theorem Good.fits (hg : F.Good C W y lib) : F.Fits C W y lib :=
  ⟨fun i _ => hg.gates i,hg.queries⟩

theorem read_update (C : CutSeq n) (y : Fin m → ℝ) (i : Fin m) (z : ℝ)
    {J : Type} (v : J → Ref n q m) (hv : ∀ j, Before i.val (v j)) :
    reads C (Function.update y i z) ∘ v = reads C y ∘ v := by
  funext j
  have h := hv j
  simp only [Function.comp_apply]
  cases e : v j with
  | inl => rfl
  | inr v' =>
    cases v' with
    | inl p => rcases p with ⟨k,_|l⟩ <;> rfl
    | inr k =>
      have hk : k ≠ i := Fin.ne_of_val_ne (h k e).ne
      exact Function.update_of_ne hk _ _

theorem state_push (C : CutSeq n) (y : Fin m → ℝ) (o : ScalarOp a b K A ι)
    (j : Fin b) (h : F.num < m)
    (he : o.eval ((F.state C y).2 ∘ o.src) = (j,y ⟨F.num,h⟩)) :
    (F.push o j h).state C y = scalarNext (F.state C y).2 o := by
  simp only [scalarNext,he]
  simp only [state,push,Prod.mk.injEq,true_and]
  funext i
  simp only [Function.comp_apply,write]
  cases o.route j i <;> rfl

theorem Fits.push {o : ScalarOp a b K A ι} {j : Fin b} {h : F.num < m}
    (hf : (F.push o j h).Fits C W y lib) (hl : M.Library lib)
    (ho : M.code F.pc = .scalar o) :
    F.Fits C W y lib ∧ (F.push o j h).state C y = scalarNext (F.state C y).2 o := by
  refine ⟨⟨?_,hf.queries⟩,state_push C y o j h ?_⟩
  · intro i hi
    have hne : i ≠ ⟨F.num,h⟩ := Fin.ne_of_val_ne hi.ne
    simpa only [Frame.push,Function.update_of_ne hne] using
      hf.gates i (Nat.lt_succ_of_lt hi)
  · apply (hl.scalar _ _ ho _ _ _).mp
    simpa only [Frame.push,Function.update_self] using
      hf.gates ⟨F.num,h⟩ (Nat.lt_succ_self _)

theorem Good.push (hg : F.Good C W y lib) (hl : M.Library lib)
    {o : ScalarOp a b K A ι} (ho : M.code F.pc = .scalar o) (h : F.num < m) :
    ∃ j y', (F.push o j h).Good C W y' lib ∧
      (F.push o j h).state C y' = scalarNext (F.state C y).2 o := by
  let i : Fin m := ⟨F.num,h⟩
  obtain ⟨j,z,he⟩ : ∃ j z, o.eval ((F.state C y).2 ∘ o.src) = (j,z) :=
    ⟨_,_,rfl⟩
  let y' := Function.update y i z
  have hm : (F.state C y').2 = (F.state C y).2 := read_update C y i z F.mem F.memReady
  refine ⟨j,y',⟨?_,?_⟩,?_⟩
  · intro k
    by_cases hk : k = i
    · subst k
      change (lib (Function.update F.ops i (o.tag j) i)).Valid
        (reads C y' ∘ Function.update F.args i (F.mem ∘ o.src) i) (y' i)
      rw [Function.update_self,Function.update_self]
      apply (hl.scalar _ _ ho _ _ _).mpr
      change o.eval ((F.state C y').2 ∘ o.src) = _
      rw [hm,he]
      simp [y']
    · change (lib (Function.update F.ops i (o.tag j) k)).Valid
        (reads C y' ∘ Function.update F.args i (F.mem ∘ o.src) k) (y' k)
      rw [Function.update_of_ne hk,Function.update_of_ne hk]
      unfold y'
      rw [read_update C y i z _ (F.argReady k),Function.update_of_ne hk]
      exact hg.gates k
  · intro k hk
    change W k = vec (reads C (Function.update y i z) ∘ F.pts k)
    rw [read_update C y i z _ (F.ptReady k)]
    exact hg.queries k hk
  · rw [← hm]
    apply state_push
    rw [hm,he]
    simp [y',i]

variable {pc : K} {mem : A → Ref n q m} {ready : ∀ i, Before F.num (mem i)}
    {src : Fin n → A} {done : Bool} {h : F.len < q}

theorem Fits.append (hf : (F.append pc mem ready src done h).Fits C W y lib) :
    F.Fits C W y lib ∧ W F.len = vec ((F.state C y).2 ∘ src) := by
  refine ⟨⟨hf.gates,?_⟩,?_⟩
  · intro i hi
    have hne : i ≠ ⟨F.len,h⟩ := Fin.ne_of_val_ne hi.ne
    simpa only [Frame.append,Function.update_of_ne hne] using
      hf.queries i (Nat.lt_succ_of_lt hi)
  · simpa only [Frame.append,Function.update_self] using
      hf.queries ⟨F.len,h⟩ (Nat.lt_succ_self _)

theorem Good.append (hg : F.Good C W y lib)
    (hw : W F.len = vec ((F.state C y).2 ∘ src)) :
    (F.append pc mem ready src done h).Good C W y lib := by
  refine ⟨hg.gates,?_⟩
  intro i hi
  change i.val < F.len+1 at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|hi
  · have he : i ≠ ⟨F.len,h⟩ := Fin.ne_of_val_ne hi.ne
    simpa only [Frame.append,Function.update_of_ne he] using hg.queries i hi
  · have he : i = ⟨F.len,h⟩ := Fin.ext hi
    subst i
    simpa only [Frame.append,Function.update_self] using hw

theorem state_ask (C : CutSeq n) (y : Fin m → ℝ) (o : QueryOp n K A)
    (h : F.len < q) : (F.ask o h).state C y =
      queryNext (F.state C y).2 o (some (C F.len)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [state,ask,append,load,Function.comp_apply,queryNext]
  cases o.route i with
  | inl => rfl
  | inr u => cases u <;> rfl

end Feasibility.Survivors.Trial.WordMachine.Frame
