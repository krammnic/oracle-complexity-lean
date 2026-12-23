import Feasibility.FreeSelectorContinuity
import Feasibility.FreeSelectorValue

/-! # A measurable approximate center

Fix one countable dense sequence independently of all inputs and histories.
Test feasibility and compare with every feasible member of that sequence.
The least successful index is measurable. The tests are countable, so this
selection rule is for the unrestricted query model. -/
noncomputable section
namespace Feasibility.Free.Data
open TopologicalSpace
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable (P : Data d ι)

def live (B : ℝ) := (∃ x, P.ok x) ∧ ∀ y, P.ok y → B ≤ P.value y

def candidate (i : ℕ) :=
  P.ok (denseSeq (d → ℝ) i) ∧
  ∀ j, P.ok (denseSeq (d → ℝ) j) →
    P.value (denseSeq (d → ℝ) i) ≤ P.value (denseSeq (d → ℝ) j) + tol

theorem candidate_good {i : ℕ} (hi : P.candidate i) :
    P.good (denseSeq (d → ℝ) i) := by
  refine ⟨hi.1, ?_⟩
  intro y hy
  by_contra! h
  obtain ⟨j, hj, hj'⟩ := P.exists_dense_lt hy (lt_sub_iff_add_lt.mpr h)
  exact not_lt_of_ge (hi.2 j hj) (lt_sub_iff_add_lt.mp hj')

theorem exists_candidate {B : ℝ} (hb : P.live B) : ∃ i, P.candidate i := by
  let V := P.value '' {y | P.ok y}
  have hav : V.Nonempty := Set.Nonempty.image _ hb.1
  have hV : BddBelow V := by
    refine ⟨B, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hb.2 y hy
  obtain ⟨_, ⟨x, hx, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hav
    (lt_add_of_pos_right (sInf V) (by norm_num [tol] : 0 < tol))
  obtain ⟨i, hi, hi'⟩ := P.exists_dense_lt hx ht
  exact ⟨i, hi, fun j hj =>
    hi'.le.trans (add_le_add_right (csInf_le hV ⟨_, hj, rfl⟩) _)⟩

open Classical in
/-- Use a fixed fallback on states where the test has no successful index. -/
def pick := if h : ∃ i, P.candidate i then denseSeq (d → ℝ) (Nat.find h) else 0

theorem picked {B : ℝ} (hb : P.live B) : P.good P.pick := by
  classical
  have h := P.exists_candidate hb
  rw [pick, dif_pos h]
  exact P.candidate_good (Nat.find_spec h)

namespace Observable
variable {T : Type*} [MeasurableSpace T] {P : T → Data d ι}

theorem candidate (hP : Observable P) (i : ℕ) :
    MeasurableSet {t | (P t).candidate i} := by
  have ho (k : ℕ) := hP.ok (x := fun _ => denseSeq (d → ℝ) k) measurable_const
  have hv (k : ℕ) := hP.value (x := fun _ => denseSeq (d → ℝ) k) measurable_const
  simp only [Data.candidate, Set.setOf_and, Set.setOf_forall]
  refine (ho i).inter (MeasurableSet.iInter ?_)
  intro j
  simp only [imp_iff_not_or, Set.setOf_or]
  exact (ho j).compl.union (measurableSet_le (hv i) ((hv j).add measurable_const))

theorem pick (hP : Observable P) : Measurable (fun t => (P t).pick) := by
  classical
  let S := {t | ∃ i, (P t).candidate i}
  have hs : MeasurableSet S := by
    simp only [S, Set.setOf_exists]
    exact MeasurableSet.iUnion hP.candidate
  have hf : Measurable (fun t : S => Nat.find t.property) := by
    apply measurable_find
    intro k
    exact measurable_subtype_coe (hP.candidate k)
  exact ((measurable_of_countable (denseSeq (d → ℝ))).comp hf).dite
    (g := fun _ => 0) measurable_const hs

end Observable
end Feasibility.Free.Data
