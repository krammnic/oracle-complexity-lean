import Feasibility.Edges
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A deterministic first-failed-halfspace oracle. Labels of the
failed halfspaces are used internally and are never given to the solver. -/
noncomputable section
namespace Feasibility.Edges
open Finset
open scoped RealInnerProductSpace
variable {I X : Type*} [LinearOrder I] [Fintype I] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X]

/-- At a common prefix a test has the same normal and threshold.
Flipping its own bit makes the two acceptable regions disjoint. -/
structure Tests (I X : Type*) [LinearOrder I] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] where
  a : World I → I → X
  d : World I → I → ℝ
  unit : ∀ w i, ‖a w i‖ = 1
  past : ∀ w i j, j < i → a w j = a (toggle i w) j ∧ d w j = d (toggle i w) j
  incompatible : ∀ w i x, d w i ≤ ⟪a w i, x⟫ →
    ⟪a (toggle i w) i, x⟫ < d (toggle i w) i

namespace Tests
variable (T : Tests I X)

def region (w : World I) := {x : X | ∀ i, T.d w i ≤ ⟪T.a w i, x⟫}

omit [Fintype I] in
theorem convex (w : World I) : Convex ℝ (T.region w) := by
  intro x hx y hy a b ha hb hab i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    _ = a * T.d w i + b * T.d w i := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)

def bad (w : World I) (x : X) : Finset I :=
  univ.filter (fun j => ⟪T.a w j,x⟫ < T.d w j)

theorem mem_bad (w : World I) (x : X) (j : I) :
    j ∈ T.bad w x ↔ ⟪T.a w j,x⟫ < T.d w j := by simp [bad]

def first (s : Finset I) : Option I := if h : s.Nonempty then some (s.min' h) else none

def charge (w : World I) (x : X) := first (T.bad w x)
def oracle (w : World I) (x : X) := (T.charge w x).map (T.a w)

omit [Fintype I] in
theorem first_iff {s : Finset I} {j : I} :
    first s = some j ↔ j ∈ s ∧ ∀ k ∈ s, j ≤ k := by
  unfold first
  split
  next h =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨min'_mem _ _, fun k hk => min'_le _ _ hk⟩
    · rintro ⟨hm, hl⟩
      exact le_antisymm (min'_le _ _ hm) (hl _ (min'_mem _ _))
  next h =>
    simp [not_nonempty_iff_eq_empty.mp h]

theorem accepts (w : World I) (x : X) : T.oracle w x = none ↔ x ∈ T.region w := by
  simp only [oracle, charge, Option.map_eq_none_iff, first]
  split
  next h =>
    obtain ⟨j,hj⟩ := h
    exact iff_of_false (by simp) (fun hx => not_lt_of_ge (hx j) ((T.mem_bad _ _ _).mp hj))
  next h =>
    exact iff_of_true rfl fun i => le_of_not_gt fun hi => h ⟨i, (T.mem_bad _ _ _).mpr hi⟩

theorem separates (w : World I) (x a : X) (h : T.oracle w x = some a) :
    ‖a‖ = 1 ∧ ∀ y ∈ T.region w, 0 < ⟪a, y-x⟫ := by
  unfold oracle charge at h
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨T.unit _ _, fun y hy => ?_⟩
  rw [inner_sub_right]
  exact sub_pos.mpr (lt_of_lt_of_le ((T.mem_bad _ _ _).mp (first_iff.mp hj).1) (hy j))

/-- The oracle has Borel fibers, including for all sets of replies. -/
theorem fibers [MeasurableSpace X] [BorelSpace X] (w : World I) (U : Set (Option X)) :
    MeasurableSet (T.oracle w ⁻¹' U) := by
  have hb (j : I) : MeasurableSet {x | j ∈ T.bad w x} := by
    simp only [T.mem_bad]
    exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hf (s : Finset I) : MeasurableSet {x | T.bad w x = s} := by
    have e : {x | T.bad w x = s} = ⋂ j, {x | j ∈ T.bad w x ↔ j ∈ s} := by
      ext x
      simp only [Set.mem_setOf, Set.mem_iInter, Finset.ext_iff]
    rw [e]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ∈ s
    · simpa only [hj, iff_true] using hb j
    · simp only [hj, iff_false]
      exact (hb j).compl
  have e : T.oracle w ⁻¹' U =
      ⋃ s ∈ {s : Finset I | (first s).map (T.a w) ∈ U}, {x | T.bad w x = s} := by
    ext x
    simp [oracle, charge]
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun s _ => hf s)

theorem early (w : World I) (i : I) (x : X) (h : i ∈ T.bad w x)
    (hc : T.charge w x ≠ some i) :
    ∃ a, T.oracle w x = some a ∧ T.oracle (toggle i w) x = some a := by
  let j := (T.bad w x).min' ⟨i,h⟩
  have hj : T.charge w x = some j := dif_pos (show (T.bad w x).Nonempty from ⟨i,h⟩)
  have he := first_iff.mp hj
  have hji : j < i := lt_of_le_of_ne (he.2 i h) (by intro eq; exact hc (hj.trans (congrArg some eq)))
  have eq (k : I) (hk : k < i) : k ∈ T.bad w x ↔ k ∈ T.bad (toggle i w) x := by
    rw [T.mem_bad, T.mem_bad, (T.past w i k hk).1, (T.past w i k hk).2]
  have hj' : T.charge (toggle i w) x = some j := by
    apply first_iff.mpr
    refine ⟨(eq _ hji).mp he.1, fun k hk => ?_⟩
    by_cases hi : k < i
    · exact he.2 k ((eq _ hi).mpr hk)
    · exact hji.le.trans (le_of_not_gt hi)
  exact ⟨T.a w j, by rw [oracle, hj]; rfl,
    by rw [oracle, hj', (T.past w i j hji).1]; rfl⟩

theorem charging : Charging T.oracle T.charge := by
  constructor
  intro w i x h h'
  by_cases hi : i ∈ T.bad w x
  · exact T.early w i x hi h
  have hi' := T.incompatible w i x (le_of_not_gt (mt (T.mem_bad w x i).mpr hi))
  obtain ⟨a,ha,hb⟩ := T.early (toggle i w) i x ((T.mem_bad _ _ _).mpr hi') h'
  rw [twice] at hb
  exact ⟨a,hb,ha⟩

end Tests
end Feasibility.Edges
