import Feasibility.GateProgram

/-! # Concatenation and routing of finite scalar circuits -/
noncomputable section
namespace Feasibility.Gate.Circuit
variable {X Y Z ι : Type} {a g h m D : ℕ} (C : Circuit X ι g a) (E : Circuit Y ι h a)
  (f : Y → X ⊕ Fin g)

def value (x : X → ℝ) (y : Fin g → ℝ) := Sum.elim x y

def extend (h : ℕ) : X ⊕ Fin g → X ⊕ Fin (g+h) := Sum.map id (Fin.castAdd h)

def next (h : ℕ) : Y ⊕ Fin h → X ⊕ Fin (g+h) :=
  Sum.elim (extend h ∘ f) (Sum.inr ∘ Fin.natAdd g)

def chain : Circuit X ι (g+h) a :=
  Fin.append (fun i => ((C i).1, extend h ∘ (C i).2))
    (fun i => ((E i).1, next f h ∘ (E i).2))

theorem chain_ordered (hc : Earlier C) (he : Earlier E) : Earlier (chain C E f) := by
  intro i j k
  cases i using Fin.addCases with
  | left i =>
    simp only [chain,Fin.append_left,Function.comp_apply]
    cases ha : (C i).2 j with
    | inl x => simp [extend]
    | inr l =>
      intro hx
      obtain rfl := Sum.inr.inj hx
      exact hc i j l ha
  | right i =>
    simp only [chain,Fin.append_right,Function.comp_apply]
    cases ha : (E i).2 j with
    | inl x =>
      simp only [next, Sum.elim_inl, Function.comp_apply]
      cases f x with
      | inl v => simp [extend]
      | inr l =>
        intro hx
        obtain rfl := Sum.inr.inj hx
        exact show l.val < g+i.val by omega
    | inr l =>
      intro hx
      obtain rfl := Sum.inr.inj hx
      exact (Fin.natAdd_lt_natAdd_iff g).mpr (he i j l ha)

@[simp] theorem extend_value (x : X → ℝ) (y : Fin g → ℝ) (z : Fin h → ℝ) (i : X ⊕ Fin g) :
    value x (Fin.append y z) (extend h i) = value x y i := by
  cases i <;> simp [value,extend]

theorem chain_run (lib : ι → Graph (Fin a) m D) (x : X → ℝ)
    (y : Fin g → ℝ) (z : Fin h → ℝ) :
    Run (chain C E f) lib x (Fin.append y z) ↔ Run C lib x y ∧ Run E lib (value x y ∘ f) z := by
  have he (i : Fin g) : args (chain C E f) x (Fin.append y z) (Fin.castAdd h i) =
      args C x y i := by
    funext j
    simp only [args,chain,Fin.append_left,Function.comp_apply]
    exact extend_value x y z _
  have hf (i : Fin h) : args (chain C E f) x (Fin.append y z) (Fin.natAdd g i) =
      args E (value x y ∘ f) z i := by
    funext j
    simp only [args,chain,Fin.append_right,Function.comp_apply]
    cases (E i).2 j with
    | inl u => exact extend_value x y z (f u)
    | inr u => exact Fin.append_right y z u
  constructor
  · intro r
    constructor
    · intro i
      have ht := r (Fin.castAdd h i)
      rw [he,Fin.append_left] at ht
      simpa only [chain, Fin.append_left] using ht
    · intro i
      have ht := r (Fin.natAdd g i)
      rw [hf,Fin.append_right] at ht
      simpa only [chain, Fin.append_right] using ht
  · rintro ⟨r,s⟩ i
    cases i using Fin.addCases with
    | left i =>
      rw [he, Fin.append_left]
      simpa only [chain, Fin.append_left] using r i
    | right i =>
      rw [hf, Fin.append_right]
      simpa only [chain, Fin.append_right] using s i

theorem split_values (y : Fin (g+h) → ℝ) : ∃ v w, y = Fin.append (m := g) (n := h) v w := by
  refine ⟨y ∘ Fin.castAdd h,y ∘ Fin.natAdd g,?_⟩
  funext i
  cases i using Fin.addCases <;> simp

def route (s : Fin g → Fin a → X → Y) : Circuit Y ι g a :=
  fun i => ((C i).1,fun j => Sum.map (s i j) id ((C i).2 j))

theorem route_ordered (s : Fin g → Fin a → X → Y) (hc : Earlier C) :
    Earlier (route C s) := by
  intro i j k
  simp only [route]
  cases he : (C i).2 j with
  | inl => simp
  | inr u =>
    intro hh
    obtain rfl := Sum.inr.inj hh
    exact hc i j u he

theorem route_run (s : Fin g → Fin a → X → Y) (lib : ι → Graph (Fin a) m D)
    (x : X → ℝ) (u : Y → ℝ) (y : Fin g → ℝ)
    (hs : ∀ i j w, (C i).2 j = .inl w → u (s i j w) = x w) :
    Run (route C s) lib u y ↔ Run C lib x y := by
  have he (i : Fin g) : args (route C s) u y i = args C x y i := by
    funext j
    simp only [args,route,Function.comp_apply]
    cases hh : (C i).2 j with
    | inr => rfl
    | inl w => exact hs i j w hh
  unfold Run
  simp only [he,route]
end Feasibility.Gate.Circuit
