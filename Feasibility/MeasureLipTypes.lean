import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! # Measurable replies and finite transcripts

An optional observation is a disjoint sum with a singleton. A finite list
is observed by its length and its sequence of optional entries. This gives
the usual Borel structure on each fixed-length component. -/
noncomputable section
namespace Feasibility.Free

variable {α β S : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace S]

private def optionCode (α : Type) : Option α ≃ α ⊕ Unit := Equiv.optionEquivSumPUnit α

instance optionSpace : MeasurableSpace (Option α) :=
  MeasurableSpace.comap (optionCode α) inferInstance

theorem measurable_some {x : S → α} (hx : Measurable x) :
    Measurable (fun s => some (x s)) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := ht
  exact (measurable_inl.comp hx) hu

theorem measurable_cases {f : Option α → β} (hs : Measurable (fun a => f (some a))) :
    Measurable f := by
  have he : Measurable (f ∘ (optionCode α).symm) :=
    measurable_sum hs (measurable_const (a := f none))
  have hh : Measurable (optionCode α) := comap_measurable _
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using he.comp hh

theorem measurable_getD {x : S → Option α} (hx : Measurable x) (a : α) :
    Measurable (fun s => (x s).getD a) :=
  (measurable_cases (f := fun z => z.getD a) measurable_id).comp hx

theorem measurable_isSome {x : S → Option α} (hx : Measurable x) :
    Measurable (fun s => (x s).isSome) :=
  (measurable_cases (f := Option.isSome) measurable_const).comp hx

theorem measurable_option [Inhabited α] {x : S → Option α} (hx : Measurable x)
    {f : S → β} (hf : Measurable f) {g : S → α → β}
    (hg : Measurable (fun p : S × α => g p.1 p.2)) :
    Measurable (fun s => Option.casesOn (motive := fun _ => β) (x s) (f s) (g s)) := by
  have h : MeasurableSet {s | (x s).isSome = true} :=
    measurable_isSome hx (measurableSet_singleton true)
  have he : (fun s => Option.casesOn (motive := fun _ => β) (x s) (f s) (g s)) =
      (fun s => if (x s).isSome then g s ((x s).getD default) else f s) := by
    funext s
    cases x s <;> rfl
  rw [he]
  exact Measurable.ite h (hg.comp (measurable_id.prodMk (measurable_getD hx _))) hf

private def listCode (l : List α) : ℕ × (ℕ → Option α) := (l.length,fun n => l[n]?)

instance listSpace : MeasurableSpace (List α) :=
  MeasurableSpace.comap listCode inferInstance

theorem measurable_length {l : S → List α} (hl : Measurable l) :
    Measurable (fun s => (l s).length) :=
  ((comap_measurable listCode).comp hl).fst

theorem measurable_entry {l : S → List α} (hl : Measurable l) (n : ℕ) :
    Measurable (fun s => (l s)[n]?) :=
  ((comap_measurable listCode).comp hl).snd.eval

theorem measurable_list {l : S → List α} (hn : Measurable (fun s => (l s).length))
    (he : ∀ n : ℕ, Measurable (fun s => (l s)[n]?)) : Measurable l := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := ht
  exact (hn.prodMk (measurable_pi_lambda _ he)) hu

theorem measurable_cons {x : S → α} {l : S → List α} (hx : Measurable x) (hl : Measurable l) :
    Measurable (fun s => x s :: l s) := by
  apply measurable_list
  · exact (measurable_of_countable Nat.succ).comp (measurable_length hl)
  intro n
  cases n with
  | zero => exact measurable_some hx
  | succ n => simp only [List.getElem?_cons_succ]; exact measurable_entry hl n

theorem measurable_tail {l : S → List α} (hl : Measurable l) :
    Measurable (fun s => (l s).tail) := by
  apply measurable_list
  · simp only [List.length_tail]
    exact (measurable_of_countable (fun n : ℕ => n - 1)).comp (measurable_length hl)
  intro n
  simp only [List.getElem?_tail]
  exact measurable_entry hl _

/-- A right fold with a measurable update is measurable. The proof uses
a countable partition by transcript length, with no bound on that length. -/
theorem measurable_fold [Inhabited α] (f : List α → β) (g : α → β → β)
    (hg : Measurable (fun p : α × β => g p.1 p.2))
    (hc : ∀ a l, f (a :: l) = g a (f l)) : Measurable f := by
  have aux {T : Type} [MeasurableSpace T] (n : ℕ) (l : T → List α)
      (hl : Measurable l) (hn : ∀ t, (l t).length = n) :
      Measurable (fun t => f (l t)) := by
    induction n generalizing l with
    | zero =>
      have he : l = fun _ => [] := funext fun t => List.length_eq_zero_iff.mp (hn t)
      rw [he]
      exact measurable_const
    | succ n ih =>
      have he : (fun t => f (l t)) =
          fun t => g ((l t)[0]?.getD default) (f (l t).tail) := by
        funext t
        have h := hn t
        cases hl : l t with
        | nil => simp [hl] at h
        | cons a r => exact hc a r
      rw [he]
      exact hg.comp ((measurable_getD (measurable_entry hl 0) _).prodMk
        (ih _ (measurable_tail hl) (by intro t; simp [hn t])))
  let p := fun n : ℕ => {l : List α | l.length = n}
  have hm (n : ℕ) : MeasurableSet (p n) :=
    measurable_length (measurable_id (α := List α)) (measurableSet_singleton n)
  intro t ht
  have he : f ⁻¹' t =
      ⋃ n : ℕ, Subtype.val '' {l : p n | f l.val ∈ t} := by
    ext l
    constructor
    · exact fun h => Set.mem_iUnion.mpr ⟨l.length,⟨l,rfl⟩,h,rfl⟩
    · intro h
      obtain ⟨n,l,hl,rfl⟩ := Set.mem_iUnion.mp h
      exact hl
  rw [he]
  exact MeasurableSet.iUnion fun n => (hm n).subtype_image
    (aux n (fun l : p n => l.val) measurable_subtype_coe (fun l => l.property) ht)

end Feasibility.Free
