import Feasibility.Controller

/-!
# Arithmetic implementation of the decision rule

The controller's priority type determines a unique answer. A scan of
rational keys and the stored scores therefore gives the same edit,
including ties, as the specification with absolute logarithmic errors.
-/
noncomputable section
namespace Feasibility.Edits.Controller
open Matrix Determinant Progress Endpoint Center
open scoped Matrix ComplexOrder

variable {p : ℕ} {E Q : Fin p → ℝ}

theorem Priority.unique (a b : Priority E Q) : a = b := by
  cases a with
  | correct i hi top first =>
    cases b with
    | correct j hj best early =>
      have he := le_antisymm (first j (best i)) (early i (top j))
      subst j
      rfl
    | delete j hj ok earlier => exact False.elim ((not_lt_of_ge hi) (ok i))
    | problem ok large => exact False.elim ((not_lt_of_ge hi) (ok i))
  | delete i hi ok first =>
    cases b with
    | correct j hj best early => exact False.elim ((not_lt_of_ge hj) (ok j))
    | delete j hj good early =>
      have he := le_antisymm (first j hj) (early i hi)
      subst j
      rfl
    | problem good large => exact False.elim ((not_lt_of_ge hi) (large i))
  | problem ok large =>
    cases b with
    | correct j hj best early => exact False.elim ((not_lt_of_ge hj) (ok j))
    | delete j hj good early => exact False.elim ((not_lt_of_ge hj) (large j))
    | problem good high => rfl

def ratio (x y : ℝ) := max (x/y) (y/x)

def scan (r s Q : Fin p → ℝ) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
    Priority (fun i => |err (r i) (s i)|) Q := by
  let E := fun i => ratio (r i) (s i)
  have threshold (i : Fin p) : h₀ ≤ |err (r i) (s i)| ↔ 101/100 ≤ E i :=
    Bank.correction_test (hr i) (hs i)
  have cmp (i j : Fin p) : |err (r i) (s i)| ≤ |err (r j) (s j)| ↔ E i ≤ E j := by
    rw [← Real.exp_le_exp, Bank.error_key (hr i) (hs i), Bank.error_key (hr j) (hs j)]
    rfl
  let hi := Finset.univ.filter fun i => 101/100 ≤ E i
  by_cases he : hi.Nonempty
  · let m := hi.max' he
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
    exact .correct i ((threshold i).mpr
      (((Finset.mem_filter.mp (hi.max'_mem he)).2).trans (top m)))
      (fun j => (cmp _ _).mpr (top j))
      (fun j hj => winners.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (Finset.mem_filter.mp (winners.min'_mem hn)).2.trans ((cmp i j).mp hj)⟩))
  · have ok : ∀ j, |err (r j) (s j)| < h₀ := fun j => lt_of_not_ge fun hj =>
      he ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (threshold j).mp hj⟩⟩
    let low := Finset.univ.filter fun i => Q i ≤ β
    by_cases hq : low.Nonempty
    · exact .delete (low.min' hq) (Finset.mem_filter.mp (low.min'_mem hq)).2 ok
        (fun j hj => low.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
    · exact .problem ok fun j => lt_of_not_ge fun hj =>
        hq ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

theorem scan_eq {d : Type*} [Fintype d] [DecidableEq d] {l : d → ℝ} {A : ℝ}
    (B : Board l A) :
    scan B.S.r B.S.s (Bank.data l (slackRows B.N B.S.r)).scores B.S.reference B.S.slack =
      priority (fun i => |err (B.S.r i) (B.S.s i)|) (score l (slackRows B.N B.S.r)) :=
  Priority.unique _ _

theorem corrected_ref {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (if 0 ≤ err x y then x/(1+w) else x*(1+w)) =
    (if y ≤ x then x/(1+w) else x*(1+w)) := by
  simp only [err, sub_nonneg, Real.log_le_log_iff hy hx]

end Feasibility.Edits.Controller
