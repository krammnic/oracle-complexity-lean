import Feasibility.EditRun
import Feasibility.DeterminantSupport

/-!
# Priority and row order for the edit controller

The row at index zero is the oldest active cut. A temporary reindexing
exposes the affected row in the format used by the local edit lemmas.
-/
noncomputable section
namespace Feasibility.Edits.Controller
open Matrix Determinant Progress Endpoint Center
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d] {p n : ℕ}
    {l : d → ℝ} {U A : ℝ} {v : d → ℝ}

/-- Move index i to the distinguished slot, preserving relative order. -/
def expose (i : Fin (p+1)) : Fin p ⊕ Unit ≃ Fin (p+1) :=
  (Equiv.optionEquivSumPUnit (Fin p)).symm.trans (finSuccEquiv' i).symm

@[simp] theorem expose_old (i : Fin (p+1)) (j : Fin p) :
    expose i (.inl j) = i.succAbove j := rfl

@[simp] theorem expose_new (i : Fin (p+1)) :
    expose i (.inr ()) = i := rfl

@[simp] theorem append_old (j : Fin p) :
    (expose (Fin.last p)).symm j.castSucc = .inl j := by
  apply (expose (Fin.last p)).injective
  simp

@[simp] theorem append_new (p : ℕ) :
    (expose (Fin.last p)).symm (Fin.last p) = .inr () := by
  apply (expose (Fin.last p)).injective
  simp

def rest (S : State d (Fin (p+1))) (i : Fin (p+1)) : State d (Fin p) where
  X := S.X
  z := S.z
  a := S.a
  T := S.T
  h := S.h
  ρ := S.ρ ∘ i.succAbove
  r := S.r ∘ i.succAbove
  s := S.s ∘ i.succAbove
  hpos := S.hpos
  shift := fun j => S.shift (i.succAbove j)
  reference := fun j => S.reference (i.succAbove j)
  slack := fun j => S.slack (i.succAbove j)

def kept (N : Matrix (Fin (p+1)) d ℝ) (i : Fin (p+1)) : Matrix (Fin p) d ℝ :=
  Matrix.of (N ∘ i.succAbove)

variable (S : State d (Fin (p+1))) (N : Matrix (Fin (p+1)) d ℝ) (i : Fin (p+1))

omit [Fintype d] [DecidableEq d] in
theorem expose_state :
    reState (expose i) S =
      addRow (rest S i) (S.ρ i) (S.r i) (S.s i) (S.shift i) (S.reference i) (S.slack i) := by
  simp only [reState, rest, addRow, State.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> cases j <;> rfl

omit [Fintype d] [DecidableEq d] in
theorem expose_rows : reRows (expose i) N = attach (kept N i) (N i) := by
  ext j k
  cases j <;> rfl

theorem expose_score (l : d → ℝ) :
    score l (slackRows (attach (kept N i) (N i)) (extend (rest S i).r (S.r i))) (.inr ()) =
      score l (slackRows N S.r) i := by
  have h : score l (slackRows (reRows (expose i) N) (reState (expose i) S).r) (.inr ()) =
      score l (slackRows N S.r) i := reScore (expose i) (slackRows N S.r) l (.inr ())
  rw [expose_state, expose_rows] at h
  exact h

theorem expose_center (hc : S.Centered l N A) :
    (addRow (rest S i) (S.ρ i) (S.r i) (S.s i) (S.shift i) (S.reference i) (S.slack i)).Centered
      l (attach (kept N i) (N i)) A := by
  rw [← expose_state, ← expose_rows]
  unfold State.Centered reState
  dsimp only
  rw [reGrad, reMetric]
  exact hc

theorem expose_run {hl : ∀ j, 0 < l j} {hA : 0 ≤ A} (h : Run hl U hA v n S N) :
    Run hl U hA v n
      (addRow (rest S i) (S.ρ i) (S.r i) (S.s i) (S.shift i) (S.reference i) (S.slack i))
      (attach (kept N i) (N i)) := by
  rw [← expose_state, ← expose_rows]
  exact h.reorder _

/-- Decisions include the tie-breaking and priority conditions. -/
inductive Priority (E Q : Fin p → ℝ) where
  | correct (i : Fin p) (high : h₀ ≤ E i) (top : ∀ j, E j ≤ E i)
      (first : ∀ j, E i ≤ E j → i ≤ j)
  | delete (i : Fin p) (small : Q i ≤ β) (ok : ∀ j, E j < h₀)
      (first : ∀ j, Q j ≤ β → i ≤ j)
  | problem (ok : ∀ j, E j < h₀) (large : ∀ j, β < Q j)

/-- Finite maximization followed by a minimum index. The empty list goes
straight to the problem rule. -/
def priority (E Q : Fin p → ℝ) : Priority E Q := by
  let hi := Finset.univ.filter fun i => h₀ ≤ E i
  by_cases he : hi.Nonempty
  · let m := hi.max' he -- last index supplies a nonempty domain
    let val := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨m⟩) E
    have ub : ∀ i, E i ≤ val := fun i => Finset.le_sup' E (Finset.mem_univ i)
    let winners := Finset.univ.filter fun i => val ≤ E i
    have hn : winners.Nonempty := by
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ E
        (Finset.univ_nonempty_iff.mpr ⟨m⟩)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.sup'_le _ _ hj⟩⟩
    let i := winners.min' hn
    have top : ∀ j, E j ≤ E i := fun j =>
      (ub j).trans (Finset.mem_filter.mp (winners.min'_mem hn)).2
    exact .correct i (((Finset.mem_filter.mp (hi.max'_mem he)).2).trans (top m)) top
      (fun j hj => winners.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (Finset.mem_filter.mp (winners.min'_mem hn)).2.trans hj⟩))
  · have ok : ∀ j, E j < h₀ := fun j => lt_of_not_ge fun hj =>
      he ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let low := Finset.univ.filter fun i => Q i ≤ β
    by_cases hq : low.Nonempty
    · exact .delete (low.min' hq) (Finset.mem_filter.mp (low.min'_mem hq)).2 ok
        (fun j hj => low.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
    · exact .problem ok fun j => lt_of_not_ge fun hj =>
        hq ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Space available before any problem call. -/
theorem room (hl : ∀ j, 0 < l j) (F : Matrix (Fin p) d ℝ)
    (hq : ∀ j, β < score l F j) : (p : ℝ) * β ≤ Fintype.card d := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hq j).le
  simpa using hs.trans (total_score hl F)

end Feasibility.Edits.Controller
