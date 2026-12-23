import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! # Exact conditioning for the adaptive disclosure experiment

The coordinates may index all level/coordinate pairs at once. A visit selects
a nonempty set of coordinates, scores their values and exposes all near ties.
A further disclosure may depend on the past, the maximum and the coordinate
(the remaining-support test is an example). The fiber of a complete adaptive
history is a product, including on the finite grid when exact ties occur.
-/

noncomputable section
namespace Feasibility.Transcript
open Finset

variable {I V : Type} [DecidableEq I]

structure Test (I V : Type) where
  active : Finset I
  inhabited : active.Nonempty
  score : I → V → ℝ
  width : ℝ
  nonneg : 0 ≤ width
  force : ℝ → I → Bool

abbrev Reply (I V : Type) := ℝ × (I → Bool × Option V)

def peak (q : Test I V) (x : I → V) : ℝ :=
  q.active.sup' q.inhabited (fun i => q.score i (x i))

def tag (q : Test I V) (m : ℝ) (i : I) (v : V) : Bool × Option V :=
  if i ∈ q.active then
    if m - q.width ≤ q.score i v then (true, some v)
    else if q.force m i then (false, some v) else (false, none)
  else (false, none)

def reply (q : Test I V) (x : I → V) : Reply I V :=
  (peak q x, fun i => tag q (peak q x) i (x i))

theorem tag_high (q : Test I V) {i : I} (hi : i ∈ q.active)
    {m : ℝ} {a b : V} (hab : tag q m i b = tag q m i a)
    (ha : m - q.width ≤ q.score i a) : b = a := by
  by_cases hb : m - q.width ≤ q.score i b
  · simpa [tag, hi, ha, hb] using hab
  · cases h : q.force m i <;> simp [tag, hi, ha, hb, h] at hab

/-- Recording the maximum imposes no extra joint constraint. -/
theorem same_peak (q : Test I V) (x y : I → V)
    (h : ∀ i, tag q (peak q x) i (y i) = tag q (peak q x) i (x i)) :
    peak q y = peak q x := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    have hu : q.score i (x i) ≤ peak q x :=
      Finset.le_sup' (fun k => q.score k (x k)) hi
    by_cases hy : peak q x - q.width ≤ q.score i (y i)
    · rw [← tag_high q hi (h i).symm hy]
      exact hu
    · linarith [q.nonneg]
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' q.inhabited
      (fun k => q.score k (x k))
    change peak q x = q.score i (x i) at he
    have hb := tag_high q hi (h i) (by linarith [q.nonneg])
    rw [he, ← hb]
    exact Finset.le_sup' (fun k => q.score k (y k)) hi

theorem fiber (q : Test I V) (x y : I → V) :
    reply q y = reply q x ↔
      ∀ i, tag q (peak q x) i (y i) = tag q (peak q x) i (x i) := by
  constructor
  · intro h
    have hm : peak q y = peak q x := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    simp only [reply, hm] at ht
    exact congrFun ht
  · intro h
    unfold reply
    rw [same_peak q x y h, funext h]

/-- At every visit the next query may depend on the entire record so far. -/
abbrev Policy (I V : Type) := List (Reply I V) → Test I V

def history (p : Policy I V) (x : I → V) : ℕ → List (Reply I V)
  | 0 => []
  | t+1 => let past := history p x t
           reply (p past) x :: past

variable [DecidableEq V]

def supports (p : Policy I V) (s : I → Finset V) (x : I → V) :
    ℕ → I → Finset V
  | 0 => s
  | t+1 => fun i =>
    let q := p (history p x t)
    (supports p s x t i).filter (fun v =>
      tag q (peak q x) i v = tag q (peak q x) i (x i))

variable [Fintype I]

/-- Exact factorization for every number of visits, as sets of assignments. -/
theorem adaptive_posterior (p : Policy I V) (s : I → Finset V) (x : I → V) (t : ℕ) :
    ((Fintype.piFinset s).filter fun y => history p y t = history p x t) =
       Fintype.piFinset (supports p s x t) := by
  ext y
  simp only [Finset.mem_filter, Fintype.mem_piFinset]
  induction t with
  | zero => simp [history, supports]
  | succ t ih =>
    simp only [history, List.cons.injEq, supports, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hr, hp⟩ i
      rw [hp] at hr
      exact ⟨(ih.mp ⟨hy, hp⟩) i, (fiber _ x y).mp hr i⟩
    · intro h
      obtain ⟨hy,hp⟩ := ih.mpr (fun i => (h i).1)
      refine ⟨hy, ?_, hp⟩
      rw [hp]
      exact (fiber _ x y).mpr (fun i => (h i).2)

/-- The numerator and denominator of every conditional rectangle probability
factor. We state the identity for cardinalities, with no division by zero. -/
theorem count_posterior (p : Policy I V) (s : I → Finset V) (x : I → V) (t : ℕ)
    (E : I → Finset V) :
    (((Fintype.piFinset s).filter (fun y => history p y t = history p x t)) ∩
       Fintype.piFinset E).card = ∏ i, (supports p s x t i ∩ E i).card := by
  rw [adaptive_posterior, ← Fintype.card_piFinset
    (fun i => supports p s x t i ∩ E i)]
  congr 1
  ext y
  simp only [Finset.mem_inter, Fintype.mem_piFinset, forall_and]

end Feasibility.Transcript
