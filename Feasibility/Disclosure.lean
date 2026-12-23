import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Disclosure accounting for the finite-grid simulator

For an unfinished level we model an arbitrary product of uniform surviving
supports. We prove the conditional cost bound from the grid itself, allowing
arbitrary ties and arbitrary sign-dependent score shifts. We use sums over
the product divided by its cardinality. The exchange of one coordinate with
an independent copy is an explicit bijection.

The final theorems `Tree.randomized_disclosure` and
`Tree.randomized_query_lower_bound` average finite adaptive calculation trees
over a probability space of external tapes. Their depths may be unbounded
across tapes. Each tree must satisfy `Run`, which prescribes the update of
every support and requires complete disclosure on successful leaves. The
reduction from a convex optimization algorithm to this experiment is outside
this module.
-/

noncomputable section
namespace Feasibility.Disclosure

open Finset
open scoped Classical

/-- Conditional input to one visit. The hidden coordinates are indexed locally.
Each surviving pair is a sign and an integer offset. The affine score shift
depends on the query and the sign. Scores are in units of r/(1024m). -/
structure Visit where
  m : ℕ
  pos : 0 < m
  n : ℕ
  count : n ≤ m
  size : Fin n → ℕ
  large : ∀ i, 96 * m < size i
  atom : ∀ i, Fin (size i) ↪ Bool × Fin (64 * m)
  shift : Fin n → Bool → ℝ
  width : ℝ
  wlo : 0 ≤ width
  whi : width ≤ 16

namespace Visit
variable (v : Visit)

abbrev World := (i : Fin v.n) → Fin (v.size i)
abbrev I := Fin v.n
abbrev A (i : v.I) := Fin (v.size i)

def score (i : v.I) (a : v.A i) : ℝ :=
  v.shift i (v.atom i a).1 + ((v.atom i a).2.val : ℝ)

def near (ω : v.World) (i : v.I) : Prop :=
  ∀ j, j ≠ i → v.score j (ω j) ≤ v.score i (ω i) + v.width

def wins (ω : v.World) (i : v.I) : Prop :=
  ∀ j, j ≠ i → v.score j (ω j) < v.score i (ω i)

def bit (p : Prop) : ℝ := if p then 1 else 0

/-! ## Counting ties and resampling a hidden coordinate -/

def fringe (ω : v.World) (i : v.I) : Finset (v.A i) :=
  univ.filter fun a =>
    v.near (Function.update ω i a) i ∧ ¬ v.wins (Function.update ω i a) i

lemma score_gap {ω : v.World} {i : v.I} {a b : v.A i}
    (ha : a ∈ v.fringe ω i) (hb : b ∈ v.fringe ω i) :
    v.score i a ≤ v.score i b + 16 := by
  have hn := (mem_filter.mp ha).2.2
  have hh := (mem_filter.mp hb).2.1
  unfold wins at hn
  push_neg at hn
  obtain ⟨j, hji, hj⟩ := hn
  specialize hh j hji
  rw [Function.update_self, Function.update_of_ne hji] at hh hj
  linarith [v.whi]

/-- At most 17 offsets per sign can be near-maximal without winning strictly.
Reduction modulo 17 is injective on the relevant interval. -/
theorem fringe_card (ω : v.World) (i : v.I) : (v.fringe ω i).card ≤ 34 := by
  let code : v.A i → Bool × Fin 17 := fun a =>
    ((v.atom i a).1, ⟨(v.atom i a).2.val % 17, Nat.mod_lt _ (by decide)⟩)
  have hc : #(univ : Finset (Bool × Fin 17)) = 34 := by simp
  rw [← hc]
  apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
  intro a ha b hb hab
  have hs : (v.atom i a).1 = (v.atom i b).1 := congrArg (fun p : Bool × Fin 17 => p.1) hab
  have hr : (v.atom i a).2.val % 17 = (v.atom i b).2.val % 17 :=
    congrArg (fun p : Bool × Fin 17 => p.2.val) hab
  have h₁ := v.score_gap ha hb
  have h₂ := v.score_gap hb ha
  unfold score at h₁ h₂
  rw [hs] at h₁ h₂
  have le₁ : (v.atom i a).2.val ≤ (v.atom i b).2.val + 16 := by
    exact_mod_cast (show ((v.atom i a).2.val : ℝ) ≤ (v.atom i b).2.val + 16 by linarith)
  have le₂ : (v.atom i b).2.val ≤ (v.atom i a).2.val + 16 := by
    exact_mod_cast (show ((v.atom i b).2.val : ℝ) ≤ (v.atom i a).2.val + 16 by linarith)
  apply (v.atom i).injective
  apply Prod.ext hs
  apply Fin.ext
  omega

lemma winner_sum (ω : v.World) : ∑ i, bit (v.wins ω i) ≤ 1 := by
  unfold bit
  rw [sum_boole]
  suffices #(univ.filter (v.wins ω)) ≤ 1 by exact_mod_cast this
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hn
  exact lt_asymm ((mem_filter.mp hi).2 j (Ne.symm hn)) ((mem_filter.mp hj).2 i hn)

/-- A fresh draw in coordinate i can replace its current value without
changing the product average. -/
theorem exchange (i : v.I) (f : v.World → ℝ) :
    ∑ ω : v.World, ∑ a : v.A i, f (Function.update ω i a) =
      (v.size i : ℝ) * ∑ ω : v.World, f ω := by
  let flip : v.World × v.A i → v.World × v.A i :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have h : Function.Involutive flip := by
    intro p
    simp [flip, Function.update_idem, Function.update_eq_self]
  let e : (v.World × v.A i) ≃ (v.World × v.A i) := ⟨flip, flip, h, h⟩
  have hsum := Fintype.sum_equiv e (fun p => f (flip p).1) (fun p => f p.1)
    (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  simpa only [flip, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    using hsum

/-- Number of surviving atoms which would trigger immediate disclosure if
inserted in place of i. On a non-hit this is exactly the number removed. -/
def removed (ω : v.World) (i : v.I) : ℝ :=
  ∑ a : v.A i, bit (v.near (Function.update ω i a) i)

lemma excess (ω : v.World) (i : v.I) :
    v.removed ω i ≤ (∑ a : v.A i, bit (v.wins (Function.update ω i a) i)) + 34 := by
  let ok := fun a : v.A i =>
    v.near (Function.update ω i a) i ∧ ¬ v.wins (Function.update ω i a) i
  calc
    _ ≤ ∑ a : v.A i, (bit (v.wins (Function.update ω i a) i) + bit (ok a)) := by
      apply sum_le_sum
      intro a _
      by_cases hw : v.wins (Function.update ω i a) i <;>
        by_cases hn : v.near (Function.update ω i a) i <;> simp [ok, bit, hw, hn]
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add_left
      unfold bit
      rw [@sum_boole (v.A i) ℝ _ ok (fun a => Classical.propDecidable (ok a)) univ]
      have he : @filter _ ok (fun a => Classical.propDecidable (ok a)) univ = v.fringe ω i :=
        by ext x; simp [fringe, ok]
      rw [he]
      exact_mod_cast v.fringe_card ω i

lemma mpos : 0 < (v.m : ℝ) := by exact_mod_cast v.pos

lemma size_lo (i : v.I) : 34 * (v.m : ℝ) ≤ v.size i := by
  exact_mod_cast (show 34 * v.m ≤ v.size i by have := v.large i; omega)

lemma size_hi (i : v.I) : (v.size i : ℝ) ≤ 128 * v.m := by
  have h := Fintype.card_le_of_injective _ (v.atom i).injective
  simp at h
  exact_mod_cast (show v.size i ≤ 128 * v.m by omega)

lemma one_coordinate (i : v.I) :
    ∑ ω : v.World, bit (v.near ω i) ≤
      (∑ ω : v.World, bit (v.wins ω i)) + (Fintype.card v.World : ℝ) / v.m := by
  have h := sum_le_sum (s := (univ : Finset v.World)) (fun ω _ => v.excess ω i)
  unfold removed at h
  rw [sum_add_distrib, v.exchange i (fun ω => bit (v.near ω i)),
    v.exchange i (fun ω => bit (v.wins ω i)), sum_const, card_univ, nsmul_eq_mul] at h
  have hi := v.size_lo i
  have hs : (0 : ℝ) < v.size i := lt_of_lt_of_le (by have := v.mpos; positivity) hi
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add]
  refine h.trans (add_le_add_left ?_ _)
  rw [← mul_div_assoc, le_div_iff₀ v.mpos]
  nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (Fintype.card v.World))]

/-- At most two direct disclosures in expectation, counting ties. -/
theorem direct_sum :
    ∑ ω : v.World, ∑ i, bit (v.near ω i) ≤ 2 * (Fintype.card v.World : ℝ) := by
  rw [sum_comm]
  have h := sum_le_sum (s := univ) (fun i _ => v.one_coordinate i)
  rw [sum_add_distrib, sum_comm (f := fun i ω => bit (v.wins ω i)), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.trans
  have hw := sum_le_sum (s := univ) (fun ω _ => v.winner_sum ω)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at hw
  have hnm : (v.n : ℝ) ≤ v.m := by exact_mod_cast v.count
  have hb : (v.n : ℝ) * ((Fintype.card v.World : ℝ) / v.m) ≤
      (Fintype.card v.World : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ v.mpos]
    nlinarith [mul_le_mul_of_nonneg_right hnm (Nat.cast_nonneg (α := ℝ) (Fintype.card v.World))]
  linarith

/-! ## Expected credit per visit -/

/-- Credit is one for a disclosed pair and four times the original mass
lost from the support for every undisclosed pair. -/
def credit (s : ℝ) : ℝ := min 1 (4 * (1 - s / (128 * v.m)))

def gain (ω : v.World) (i : v.I) : ℝ :=
  (if v.near ω i then 1 else v.credit (v.size i - v.removed ω i)) - v.credit (v.size i)

lemma credit_init (i : v.I) :
    v.credit (v.size i) = 4 * (1 - (v.size i : ℝ) / (128 * v.m)) := by
  have h : 96 * (v.m : ℝ) < v.size i := by exact_mod_cast v.large i
  have hh : (3:ℝ) / 4 < v.size i / (128 * (v.m:ℝ)) := by
    rw [lt_div_iff₀ (by have := v.mpos; positivity)]
    linarith
  exact min_eq_right (by linarith)

lemma gain_le (ω : v.World) (i : v.I) :
    v.gain ω i ≤ bit (v.near ω i) + 4 * v.removed ω i / (128 * v.m) := by
  have hp := v.mpos
  unfold gain bit
  rw [credit_init]
  split
  · have hn : 0 ≤ v.removed ω i := sum_nonneg (fun _ _ => by unfold bit; split <;> norm_num)
    have h : (v.size i : ℝ) / (128 * v.m) ≤ 1 :=
      (div_le_one (by positivity)).mpr (v.size_hi i)
    linarith [show 0 ≤ 4 * v.removed ω i / (128 * v.m) by positivity]
  · unfold credit
    refine (sub_le_sub (min_le_right _ _) le_rfl).trans ?_
    exact le_of_eq (by ring)


lemma coordinate_gain (i : v.I) :
    ∑ ω : v.World, v.gain ω i ≤ 5 * ∑ ω : v.World, bit (v.near ω i) := by
  have h := sum_le_sum (s := univ) (fun ω _ => v.gain_le ω i)
  rw [sum_add_distrib] at h
  apply h.trans
  have he : (∑ ω : v.World, 4 * v.removed ω i / (128 * v.m)) =
      4 * ((v.size i : ℝ) * ∑ ω : v.World, bit (v.near ω i)) / (128 * v.m) := by
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← mul_sum]
    unfold removed
    rw [v.exchange i (fun ω => bit (v.near ω i))]
  rw [he]
  have hk : 0 ≤ ∑ ω : v.World, bit (v.near ω i) :=
    sum_nonneg (fun _ _ => by unfold bit; split <;> norm_num)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by have := v.mpos; positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (v.size_hi i) hk]

/-- The expected credit increment in a visit is at most 10.
Both sides are multiplied by the number of possible worlds. -/
theorem visit_gain :
    ∑ ω : v.World, ∑ i, v.gain ω i ≤ 10 * (Fintype.card v.World : ℝ) := by
  rw [sum_comm]
  have h := sum_le_sum (s := univ) (fun i _ => v.coordinate_gain i)
  rw [← mul_sum, sum_comm (f := fun i ω => bit (v.near ω i))] at h
  linarith [v.direct_sum]

/-- The uniform product support has positive cardinality. -/
lemma worlds_pos : 0 < (Fintype.card v.World : ℝ) := by
  let ω : v.World := fun i => ⟨0, by have := v.large i; omega⟩
  have h : Nonempty v.World := ⟨ω⟩
  exact_mod_cast Fintype.card_pos

def avgGain : ℝ := (∑ ω : v.World, ∑ i, v.gain ω i) / Fintype.card v.World

theorem avgGain_le : v.avgGain ≤ 10 := (div_le_iff₀ v.worlds_pos).mpr v.visit_gain

/-! ## Direct messages and surviving supports -/

/-- Equality of direct messages means equality of the disclosed group
and of all values in that group. -/
def sameMessage (ω η : v.World) : Prop :=
  ∀ i, (v.near ω i ↔ v.near η i) ∧ (v.near ω i → η i = ω i)

def allowed (ω : v.World) (i : v.I) (a : v.A i) : Prop :=
  if v.near ω i then a = ω i else ¬v.near (Function.update ω i a) i

lemma hidden_witness {ω : v.World} {i : v.I} (hn : ¬v.near ω i) :
    ∃ j, v.near ω j ∧ j ≠ i ∧ v.score i (ω i) + v.width < v.score j (ω j) := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j => v.score j (ω j))
    (show (univ : Finset v.I).Nonempty from ⟨i, mem_univ i⟩)
  unfold near at hn
  push_neg at hn
  obtain ⟨k, _, hk⟩ := hn
  have h := hk.trans_le (hj k (mem_univ k))
  refine ⟨j, fun l _ => ?_, ?_, h⟩
  · linarith [hj l (mem_univ l), v.wlo]
  · intro he
    subst j
    linarith [v.wlo]

/-- The fiber of a direct message is a rectangle, even for discrete ties.
The remaining restrictions and the small-support decisions thus depend only
on the message. -/
theorem rectangular (ω η : v.World) :
    v.sameMessage ω η ↔ ∀ i, v.allowed ω i (η i) := by
  constructor
  · intro h i
    unfold allowed
    split
    · exact (h i).2 ‹_›
    · rename_i hn
      obtain ⟨j, hj, hji, hl⟩ := v.hidden_witness (mt (h i).1.mpr hn)
      rw [(h j).2 ((h j).1.mpr hj)] at hl
      intro hx
      specialize hx j hji
      rw [Function.update_of_ne hji, Function.update_self] at hx
      exact not_le.mpr hl hx
  · intro h
    have fixed : ∀ i, v.near ω i → η i = ω i := by
      intro i hi
      simpa only [allowed, if_pos hi] using h i
    have lower : ∀ i, ¬ v.near ω i →
        ∃ j, v.near ω j ∧ j ≠ i ∧ v.score i (η i) + v.width < v.score j (ω j) := by
      intro i hi
      have hh := h i
      rw [allowed, if_neg hi] at hh
      unfold near at hh
      push_neg at hh
      obtain ⟨j, hji, hj⟩ := hh
      rw [Function.update_of_ne hji, Function.update_self] at hj
      by_cases hw : v.near ω j
      · exact ⟨j, hw, hji, hj⟩
      · obtain ⟨k, hk, _, hkj⟩ := v.hidden_witness hw
        exact ⟨k, hk, by rintro rfl; contradiction, by linarith [v.wlo]⟩
    intro i
    refine ⟨⟨?_, ?_⟩, fixed i⟩
    · intro hi j hji
      rw [fixed i hi]
      by_cases hn : v.near ω j
      · rw [fixed j hn]
        exact hi j hji
      · obtain ⟨k, _, _, hk⟩ := lower j hn
        by_cases hki : k = i
        · subst k
          linarith [v.wlo]
        · linarith [hi k hki, v.wlo]
    · intro hi
      by_contra hn
      obtain ⟨j, hj, hji, hlt⟩ := lower i hn
      specialize hi j hji
      rw [fixed j hj] at hi
      exact not_le.mpr hlt hi

/-- On a non-hit the number of allowed values is exactly the old size
minus the resampling count. -/
theorem retained_card (ω : v.World) (i : v.I) (hn : ¬v.near ω i) :
    ((univ.filter (v.allowed ω i)).card : ℝ) = v.size i - v.removed ω i := by
  have h : ∑ a : v.A i, (bit (v.allowed ω i a) +
      bit (v.near (Function.update ω i a) i)) = ∑ _ : v.A i, (1 : ℝ) := by
    apply sum_congr rfl
    intro a _
    by_cases ha : v.near (Function.update ω i a) i <;> simp [bit, allowed, hn, ha]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  unfold bit at h
  rw [sum_boole] at h
  exact eq_sub_of_add_eq h

/-! ## Passing through a level -/

/-- We subtract 3r/16 before rescaling, so one sign gives a nonnegative
base at every coordinate. -/
def favorable : Prop := ∀ i, ∃ b, 0 ≤ v.shift i b

def passes (ω : v.World) : Prop := ∀ i, v.score i (ω i) < 0

def bad (i : v.I) : Finset (v.A i) := univ.filter (fun a => v.score i a < 0)

lemma bad_card (h : v.favorable) (i : v.I) : (v.bad i).card ≤ 64 * v.m := by
  obtain ⟨b, hb⟩ := h i
  have hn : ∀ a ∈ v.bad i, (v.atom i a).1 ≠ b := by
    intro a ha he
    have hh := (mem_filter.mp ha).2
    unfold score at hh
    rw [he] at hh
    exact (not_le.mpr hh) (add_nonneg hb (Nat.cast_nonneg _))
  have hk : #(univ : Finset (Fin (64 * v.m))) = 64 * v.m := by simp
  rw [← hk]
  apply card_le_card_of_injOn (fun a => (v.atom i a).2) (fun _ _ => mem_univ _)
  intro x hx y hy he
  apply (v.atom i).injective
  refine Prod.ext ?_ he
  have h₁ := hn x hx
  have h₂ := hn y hy
  cases b <;> simp_all

/-- Upon passing through, every still-unreported support is small enough
to force disclosure. -/
theorem pass_credit {ω : v.World} (hf : v.favorable) (hp : v.passes ω) (i : v.I) :
    v.gain ω i = 1 - v.credit (v.size i) := by
  unfold gain
  split
  · rfl
  · rename_i hn
    rw [← v.retained_card ω i hn]
    have hsub : univ.filter (v.allowed ω i) ⊆ v.bad i := by
      intro a ha
      have hh := (mem_filter.mp ha).2
      rw [allowed, if_neg hn] at hh
      unfold near at hh
      push_neg at hh
      obtain ⟨j, hji, hj⟩ := hh
      rw [Function.update_of_ne hji, Function.update_self] at hj
      exact mem_filter.mpr ⟨mem_univ _, by linarith [hp j, v.wlo]⟩
    have hcard : ((univ.filter (v.allowed ω i)).card : ℝ) ≤ 64 * v.m :=
      by exact_mod_cast (card_le_card hsub).trans (v.bad_card hf i)
    have hbound : ((univ.filter (v.allowed ω i)).card : ℝ) / (128 * v.m) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by have := v.mpos; positivity)]
      linarith
    rw [credit, min_eq_left (by linarith)]

def fresh : Prop := v.n = v.m ∧ ∀ i, v.size i = 128 * v.m

/-- Independent fair signs at a fresh level give passage probability at
most 2^(-m), proved by counting the cartesian product. -/
theorem fresh_pass (hf : v.favorable) (hs : v.fresh) :
    2 ^ v.m * #(univ.filter v.passes) ≤ Fintype.card v.World := by
  have he : univ.filter v.passes = Fintype.piFinset v.bad := by
    ext ω
    simp [Fintype.mem_piFinset, bad, passes]
  rw [he, Fintype.card_piFinset]
  have hw : Fintype.card v.World = ∏ i : v.I, v.size i := by
    rw [Fintype.card_pi]; simp
  rw [hw]
  have h2 : (2 : ℕ)^v.m = ∏ _ : v.I, (2:ℕ) := by simp [hs.1]
  rw [h2, ← prod_mul_distrib]
  apply prod_le_prod'
  intro i _
  rw [hs.2 i]
  have := v.bad_card hf i
  omega

def passProb : ℝ := ((univ.filter v.passes).card : ℝ) / Fintype.card v.World

theorem passProb_le : v.passProb ≤ 1 := by
  apply (div_le_one v.worlds_pos).mpr
  exact_mod_cast (card_filter_le univ v.passes).trans_eq card_univ

theorem fresh_passProb (hf : v.favorable) (hs : v.fresh) : v.passProb ≤ 1/2 := by
  have hh : 2 * #(univ.filter v.passes) ≤ Fintype.card v.World :=
    (Nat.mul_le_mul_right _ (show 2 ≤ 2 ^ v.m by
      simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) v.pos)).trans (v.fresh_pass hf hs)
  rw [passProb, div_le_iff₀ v.worlds_pos]
  have h : 2 * ((univ.filter v.passes).card : ℝ) ≤ (Fintype.card v.World : ℝ) := by
    exact_mod_cast hh
  linarith


def inc (ω : v.World) : ℝ := ∑ i, v.gain ω i

def mean (f : v.World → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card v.World

lemma mean_add (f g : v.World → ℝ) :
    v.mean (fun ω => f ω + g ω) = v.mean f + v.mean g := by
  simp only [mean, sum_add_distrib, add_div]

lemma mean_mul (k : ℝ) (f : v.World → ℝ) :
    v.mean (fun ω => k * f ω) = k * v.mean f := by
  rw [mean, mean, ← mul_sum, mul_div_assoc]

lemma mean_const (c : ℝ) : v.mean (fun _ => c) = c := by
  rw [mean, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ v.worlds_pos.ne']

lemma mean_mono {f g : v.World → ℝ} (h : ∀ ω, f ω ≤ g ω) : v.mean f ≤ v.mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun ω _ => h ω)) v.worlds_pos.le

lemma mean_pass :
    v.mean (fun ω => if v.passes ω then 1 else 0) = v.passProb := by
  rw [mean, sum_boole, passProb]

lemma mean_inc : v.mean v.inc ≤ 10 := v.avgGain_le

/-! ## Additional disclosures and exact updated credit -/

lemma same_symm {ω η : v.World} (he : v.sameMessage ω η) : v.sameMessage η ω := by
  intro i
  exact ⟨(he i).1.symm, fun h => ((he i).2 ((he i).1.mpr h)).symm⟩

lemma same_trans {ω η θ : v.World} (h : v.sameMessage ω η) (g : v.sameMessage η θ) :
    v.sameMessage ω θ := by
  intro i
  exact ⟨(h i).1.trans (g i).1, fun p => ((g i).2 ((h i).1.mp p)).trans ((h i).2 p)⟩

/-- The survivor sets can be computed from the direct message. -/
theorem allowed_same {ω η : v.World} (he : v.sameMessage ω η) (i : v.I) (a : v.A i) :
    v.allowed ω i a → v.allowed η i a := by
  intro ha
  have hh : v.sameMessage ω (Function.update ω i a) := by
    apply (v.rectangular _ _).mpr
    intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self]
    · rw [Function.update_of_ne h]
      exact (v.rectangular _ _).mp (show v.sameMessage ω ω from
        fun _ => ⟨Iff.rfl, fun _ => rfl⟩) j
  have hr := (v.rectangular _ _).mp (v.same_trans (v.same_symm he) hh) i
  rwa [Function.update_self] at hr

def survivors (ω : v.World) (i : v.I) : Finset (v.A i) := univ.filter (v.allowed ω i)

theorem survivors_same {ω η : v.World} (he : v.sameMessage ω η) :
    v.survivors ω = v.survivors η := by
  funext i
  ext a
  simpa only [survivors, mem_filter, mem_univ, true_and] using
    Iff.intro (v.allowed_same he i a) (v.allowed_same (v.same_symm he) i a)

def seen (ω : v.World) (i : v.I) : Prop :=
  v.near ω i ∨ (v.survivors ω i).card ≤ 96 * v.m

lemma seen_same {ω η : v.World} (he : v.sameMessage ω η) (i : v.I) :
    v.seen ω i ↔ v.seen η i := by
  rw [seen, seen, v.survivors_same he, (he i).1]

/-- Equality of the message including the additional support disclosures. -/
def sameFull (ω η : v.World) : Prop :=
  v.sameMessage ω η ∧ ∀ i, v.seen ω i → η i = ω i

def after (ω : v.World) (i : v.I) : Finset (v.A i) :=
  if v.seen ω i then {ω i} else v.survivors ω i

theorem after_same {ω η : v.World} (he : v.sameFull ω η) : v.after ω = v.after η := by
  funext i
  by_cases hs : v.seen ω i
  · rw [after, after, if_pos hs, if_pos ((v.seen_same he.1 i).mp hs), he.2 i hs]
  · rw [after, after, if_neg hs, if_neg (mt (v.seen_same he.1 i).mpr hs), v.survivors_same he.1]

/-- The full message fiber, including forced disclosures, is exactly the
product of the remaining supports. -/
theorem full_rectangular (ω : v.World) :
    univ.filter (v.sameFull ω) = Fintype.piFinset (v.after ω) := by
  ext η
  rw [mem_filter, Fintype.mem_piFinset, and_iff_right (mem_univ _)]
  constructor
  · intro h i
    rw [after]
    split
    · exact mem_singleton.mpr (h.2 i ‹_›)
    · exact mem_filter.mpr ⟨mem_univ _, (v.rectangular _ _).mp h.1 i⟩
  · intro h
    constructor
    · apply (v.rectangular _ _).mpr
      intro i
      specialize h i
      rw [after] at h
      split at h
      · rw [mem_singleton.mp h]
        exact (v.rectangular _ _).mp (show v.sameMessage ω ω from
          fun _ => ⟨Iff.rfl, fun _ => rfl⟩) i
      · exact (mem_filter.mp h).2
    · intro i hi
      specialize h i
      rw [after, if_pos hi, mem_singleton] at h
      exact h

theorem full_card (ω : v.World) :
    #(univ.filter (v.sameFull ω)) = ∏ i, (v.after ω i).card := by
  rw [v.full_rectangular, Fintype.card_piFinset]

theorem after_large {ω : v.World} {i : v.I} (hn : ¬v.seen ω i) :
    96 * v.m < (v.after ω i).card := by
  rw [after, if_neg hn]
  exact lt_of_not_ge (fun h => hn (Or.inr h))

/-- The actual new support reproduces the credit update. For a known
coordinate the effective support is a singleton with credit one. -/
theorem gain_exact (ω : v.World) (i : v.I) :
    v.gain ω i = v.credit (v.after ω i).card - v.credit (v.size i) := by
  have small : ∀ t : ℕ, t ≤ 96 * v.m → v.credit t = 1 := by
    intro t ht
    have hh : (t : ℝ) ≤ 96 * v.m := by exact_mod_cast ht
    have hd : (t : ℝ) / (128 * v.m) ≤ 3 / 4 := by
      rw [div_le_iff₀ (by have := v.mpos; positivity)]
      linarith
    exact min_eq_left (by linarith)
  have hc : v.credit 1 = 1 := by
    simpa using small 1 (by have := v.pos; omega)
  rw [gain, after]
  by_cases h : v.near ω i
  · rw [if_pos h, if_pos (show v.seen ω i from Or.inl h), card_singleton, Nat.cast_one, hc]
  · rw [if_neg h, ← v.retained_card ω i h]
    change v.credit (v.survivors ω i).card - v.credit (v.size i) = _
    split
    · rename_i hseen
      rw [small _ (hseen.resolve_left h), card_singleton, Nat.cast_one, hc]
    · rfl

theorem inc_exact (ω : v.World) :
    v.inc ω = (∑ i, v.credit (v.after ω i).card) - ∑ i, v.credit (v.size i) := by
  simp only [inc, v.gain_exact, sum_sub_distrib]

lemma fresh_credit (hs : v.fresh) (i : v.I) : v.credit (v.size i) = 0 := by
  rw [credit, hs.2 i]
  push_cast
  rw [div_self (by have := v.mpos; positivity)]
  norm_num

/-- A pass discloses every remaining pair, including forced disclosures. -/
theorem pass_seen {ω : v.World} (hf : v.favorable) (hp : v.passes ω) (i : v.I) :
    v.seen ω i := by
  by_contra hn
  have hh := v.pass_credit hf hp i
  rw [v.gain_exact] at hh
  have h := v.after_large hn
  have hc : 96 * (v.m : ℝ) < (v.after ω i).card := by exact_mod_cast h
  have hd : (3:ℝ) / 4 < ((v.after ω i).card : ℝ) / (128 * v.m) := by
    rw [lt_div_iff₀ (by have := v.mpos; positivity)]
    linarith
  have hp' : v.credit (v.after ω i).card < 1 :=
    (min_le_right _ _).trans_lt (by linarith)
  linarith

theorem gain_nonneg (ω : v.World) (i : v.I) : 0 ≤ v.gain ω i := by
  rw [gain_exact, sub_nonneg]
  have h : (v.after ω i).card ≤ v.size i := by simpa using card_le_univ (v.after ω i)
  have hc : ((v.after ω i).card : ℝ) ≤ v.size i := by exact_mod_cast h
  have hb := div_le_div_of_nonneg_right hc (show 0 ≤ (128 : ℝ) * v.m by positivity)
  exact min_le_min le_rfl (by linarith)

/-- Actual mass removed by the extra strict inequalities. Directly disclosed
indices are charged separately. -/
def loss (ω : v.World) (i : v.I) : ℝ :=
  if v.near ω i then 0 else v.removed ω i / (128 * v.m)

theorem loss_sum :
    ∑ ω : v.World, ∑ i, v.loss ω i ≤ 2 * (Fintype.card v.World : ℝ) := by
  apply le_trans _ v.direct_sum
  rw [sum_comm, sum_comm (f := fun ω i => bit (v.near ω i))]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ ω : v.World, v.removed ω i / (128 * v.m) := by
      apply sum_le_sum
      intro ω _
      rw [loss]
      split
      · have : 0 ≤ v.removed ω i :=
          sum_nonneg (fun _ _ => by unfold bit; split <;> norm_num)
        positivity
      · exact le_rfl
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul]
      unfold removed
      rw [v.exchange i (fun ω => bit (v.near ω i)), ← div_eq_mul_inv,
        div_le_iff₀ (by have := v.mpos; positivity), mul_comm _ (128 * (v.m:ℝ))]
      exact mul_le_mul_of_nonneg_right (v.size_hi i)
        (sum_nonneg (fun _ _ => by unfold bit; split <;> norm_num))

/-- The paper's one-step potential inequality with the actual loss. -/
theorem gain_loss (ω : v.World) (i : v.I) :
    v.gain ω i ≤ bit (v.near ω i) + 4 * v.loss ω i := by
  by_cases hn : v.near ω i
  · rw [gain, if_pos hn, bit, if_pos hn, loss, if_pos hn, credit_init]
    have h : (v.size i : ℝ) / (128 * v.m) ≤ 1 :=
      (div_le_one (by have := v.mpos; positivity)).mpr (v.size_hi i)
    linarith
  · rw [loss, if_neg hn, ← mul_div_assoc]
    exact v.gain_le ω i

/-! ## Centering and rescaling a grid query -/

/-- Raw sign-offset scores, prior to centering and rescaling. -/
def raw (r : ℝ) (z : v.I → ℝ) (i : v.I) (a : v.A i) : ℝ :=
  (if (v.atom i a).1 then z i else -z i) +
    (3/16 + ((v.atom i a).2.val : ℝ) / (1024 * v.m)) * r

/-- A raw visit fixes the sign shifts and the near-tie width in grid units. -/
structure Scaled (r ξ : ℝ) (z : v.I → ℝ) : Prop where
  pos : 0 < r
  base : ∀ i b, v.shift i b = (if b then z i else -z i) * (1024 * v.m / r)
  window : v.width = ξ * (1024 * v.m / r)

variable {r ξ : ℝ} {z : v.I → ℝ}

/-- Realize a new raw query on any existing choice of supports. -/
def requery (r ξ : ℝ) (z : v.I → ℝ) (hr : 0 < r)
    (hl : 0 ≤ ξ) (hu : ξ ≤ r / (64 * v.m)) : Visit :=
  { v with
    shift := fun i b => (if b then z i else -z i) * (1024 * v.m / r)
    width := ξ * (1024 * v.m / r)
    wlo := by positivity
    whi := by
      have hm := v.mpos
      rw [le_div_iff₀ (by positivity)] at hu
      rw [← mul_div_assoc, div_le_iff₀ hr]
      linarith }

theorem requery_scaled (hr : 0 < r) (hl : 0 ≤ ξ) (hu : ξ ≤ r / (64 * v.m)) :
    (v.requery r ξ z hr hl hu).Scaled r ξ z :=
  ⟨hr, fun _ _ => rfl, rfl⟩

theorem scaled_favorable (h : v.Scaled r ξ z) : v.favorable := by
  intro i
  have hp := h.pos
  by_cases hz : 0 ≤ z i
  · exact ⟨true, by rw [h.base, if_pos rfl]; positivity⟩
  · have hn := neg_nonneg.mpr (le_of_not_ge hz)
    exact ⟨false, by rw [h.base, if_neg (by decide)]; positivity⟩

theorem raw_score (h : v.Scaled r ξ z) (i : v.I) (a : v.A i) :
    v.score i a = (v.raw r z i a - 3*r/16) * (1024 * v.m / r) := by
  rw [score, h.base, raw]
  have hp := h.pos
  have hm := v.mpos
  split <;> field_simp <;> ring

theorem raw_pass (h : v.Scaled r ξ z) (ω : v.World) :
    v.passes ω ↔ ∀ i, v.raw r z i (ω i) < 3*r/16 := by
  have hp : 0 < 1024 * (v.m:ℝ) / r := by have := h.pos; have := v.mpos; positivity
  unfold passes
  apply forall_congr'
  intro i
  rw [v.raw_score h]
  conv_rhs => rw [← sub_neg, ← mul_lt_mul_iff_of_pos_right hp, zero_mul]

theorem raw_near (h : v.Scaled r ξ z) (ω : v.World) (i : v.I) :
    v.near ω i ↔ ∀ j, v.raw r z j (ω j) - ξ ≤ v.raw r z i (ω i) := by
  have hp : 0 < 1024 * (v.m:ℝ) / r := by have := h.pos; have := v.mpos; positivity
  have hξ : 0 ≤ ξ := by
    have hh := v.wlo
    rw [h.window] at hh
    exact nonneg_of_mul_nonneg_left hh hp
  have he (j : v.I) :
      v.score j (ω j) ≤ v.score i (ω i) + v.width ↔
      v.raw r z j (ω j) - ξ ≤ v.raw r z i (ω i) := by
    rw [v.raw_score h, v.raw_score h, h.window, ← add_mul, mul_le_mul_iff_of_pos_right hp]
    constructor <;> intro hx <;> linarith
  constructor
  · intro hn j
    by_cases hj : j = i
    · subst j
      linarith
    · exact (he j).mp (hn j hj)
  · exact fun hn j _ => (he j).mpr (hn j)

/-- A stopping visit exhibits a directly disclosed maximizer above the
threshold. Every hidden score is strictly below this value minus the window. -/
theorem stop_witness (h : v.Scaled r ξ z) (ω : v.World) (hn : ¬v.passes ω) :
    ∃ k, v.near ω k ∧ 3*r/16 ≤ v.raw r z k (ω k) ∧
      (∀ j, v.raw r z j (ω j) ≤ v.raw r z k (ω k)) ∧
      ∀ i, ¬v.seen ω i → v.raw r z i (ω i) < v.raw r z k (ω k) - ξ := by
  rw [v.raw_pass h] at hn
  push_neg at hn
  obtain ⟨j, hj⟩ := hn
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun i => v.raw r z i (ω i))
    (show (univ : Finset v.I).Nonempty from ⟨j, mem_univ j⟩)
  have hξ : 0 ≤ ξ := by
    have hh := v.wlo
    rw [h.window] at hh
    exact nonneg_of_mul_nonneg_left hh (by have := v.mpos; have := h.pos; positivity)
  refine ⟨k, (v.raw_near h ω k).mpr (fun i => ?_), hj.trans (hk j (mem_univ j)),
    fun i => hk i (mem_univ i), fun i hi => ?_⟩
  · linarith [hk i (mem_univ i)]
  · by_contra! hle
    exact hi (Or.inl ((v.raw_near h ω i).mpr (fun l => by linarith [hk l (mem_univ l)])))

end Visit

/-- Finite adaptive calculation trees. A visit branches over the uniform
product of currently surviving supports. Mixtures model external random choices.
The child tree may depend on the entire current world for this upper estimate. -/
inductive Tree where
  | stop (success : Bool)
  | visit (v : Visit) (next : v.World → Tree)
  | mix (p : ℝ) (left right : Tree)

namespace Tree

def success : Tree → ℝ
  | .stop ok => if ok then 1 else 0
  | .visit v next => v.mean fun ω => success (next ω)
  | .mix p left right => p * success left + (1 - p) * success right

/-- A passed level permits a free continuation within the same query. -/
def calls : Tree → Bool → ℝ
  | .stop _, _ => 0
  | .visit v next, free => (if free then 0 else 1) +
      v.mean fun ω => calls (next ω) (decide (v.passes ω))
  | .mix p left right, free => p * calls left free + (1 - p) * calls right free

/-- Local obligations on a tree. The leaf condition is the link to the
objective family. For full success the accumulated credit must reach target.
The free flag is set precisely when the previous visit passed its threshold. -/
def Valid (target : ℝ) : Tree → Bool → ℝ → Prop
  | .stop ok, _, credit => (if ok then target else 0) ≤ credit
  | .visit v next, free, credit =>
      v.favorable ∧ (free = true → v.fresh) ∧
      ∀ ω, Valid target (next ω) (decide (v.passes ω)) (credit + v.inc ω)
  | .mix p left right, free, credit =>
      0 ≤ p ∧ p ≤ 1 ∧ Valid target left free credit ∧ Valid target right free credit

/-- Conditional cost, including arbitrarily many levels within one query.
A free continuation costs at most 20 in expected credit and a new call 30. -/
theorem accounting (t : Tree) (target : ℝ) (free : Bool) (credit : ℝ)
    (ht : Valid target t free credit) :
    target * t.success ≤ credit + 30 * t.calls free + (if free then 20 else 0) := by
  induction t generalizing free credit with
  | stop ok =>
    cases ok <;> cases free <;> simp [Valid, success, calls] at ht ⊢ <;> linarith
  | mix p left right il ir =>
    rw [Valid] at ht
    obtain ⟨hl, hr, h₁, h₂⟩ := ht
    rw [success, calls]
    linarith [mul_le_mul_of_nonneg_left (il free credit h₁) hl,
      mul_le_mul_of_nonneg_left (ir free credit h₂) (sub_nonneg.mpr hr)]
  | visit v next ih =>
    rw [Valid] at ht
    obtain ⟨hf, hs, hnext⟩ := ht
    let pay := fun ω => (next ω).calls (decide (v.passes ω))
    let prob := fun ω => (next ω).success
    have hh : v.mean (fun ω => target * prob ω) ≤
        v.mean (fun ω => credit + v.inc ω + 30 * pay ω +
          20 * (if v.passes ω then 1 else 0)) := by
      apply v.mean_mono
      intro ω
      have hh := ih ω (decide (v.passes ω)) (credit + v.inc ω) (hnext ω)
      by_cases hw : v.passes ω <;> simpa [hw, prob, pay] using hh
    rw [v.mean_mul, v.mean_add, v.mean_add, v.mean_add, v.mean_const, v.mean_mul,
      v.mean_mul, v.mean_pass] at hh
    rw [success, calls]
    change target * v.mean prob ≤
      credit + 30 * ((if free then 0 else 1) + v.mean pay) + (if free then 20 else 0)
    cases free
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [v.mean_inc, v.passProb_le]
    · simp only [↓reduceIte]
      linarith [v.mean_inc, v.fresh_passProb hf (hs rfl)]

/-- A finite valid disclosure tree with success at least two thirds
must use at least mS/45 calls on average, including the output query. -/
theorem query_lower_bound (t : Tree) (m S : ℕ) (Q : ℝ)
    (ht : Valid ((m:ℝ) * S) t false 0)
    (hs : 2 / 3 ≤ t.success) (hq : t.calls false ≤ Q + 1) :
    (m:ℝ) * S ≤ 45 * (Q + 1) := by
  have h := accounting t _ false 0 ht
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  linarith [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ (m:ℝ) * S by positivity)]

/-! ## Charging the actual changes in all mS support sizes -/

/-- All mS supports, including future levels and singletons for disclosed pairs. -/
abbrev Sizes (m S : ℕ) := Fin m × Fin S → ℕ
variable {m S : ℕ}

def total (s : Sizes m S) : ℝ :=
  ∑ j, min 1 (4 * (1 - (s j : ℝ) / (128 * m)))

theorem total_initial (hm : 0 < m) :
    total (m := m) (S := S) (fun _ => 128 * m) = 0 := by
  apply sum_eq_zero
  intro _ _
  push_cast
  rw [div_self (by positivity)]
  norm_num

theorem total_final (hm : 0 < m) {s : Sizes m S} (h : ∀ i, s i = 1) :
    total s = (m : ℝ) * S := by
  have hh : 1 / (128 * (m:ℝ)) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have he : min 1 (4 * (1 - 1 / (128 * (m:ℝ)))) = 1 := min_eq_left (by linarith)
  simp only [total, h, Nat.cast_one, he]
  simp

theorem total_nonneg (hm : 0 < m) {s : Sizes m S} (h : ∀ j, s j ≤ 128 * m) :
    0 ≤ total s := by
  apply sum_nonneg
  intro j _
  apply le_min (by norm_num)
  have hh : (s j : ℝ) / (128 * m) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast h j
  linarith

/-- A visit may affect precisely its hidden coordinates. -/
structure Update (v : Visit) (ω : v.World) (e : v.I ↪ Fin m × Fin S)
    (s t : Sizes m S) : Prop where
  dim : v.m = m
  old : ∀ i, s (e i) = v.size i
  new : ∀ i, t (e i) = (v.after ω i).card
  fixed : ∀ j, (∀ i, e i ≠ j) → t j = s j

theorem update_total {v : Visit} {ω : v.World} {e : v.I ↪ Fin m × Fin S}
    {s t : Sizes m S} (h : Update v ω e s t) :
    total t = total s + v.inc ω := by
  let c : ℕ → ℝ := fun k => min 1 (4 * (1 - (k : ℝ) / (128 * m)))
  let f := fun j => c (t j) - c (s j)
  rw [add_comm, ← sub_eq_iff_eq_add, total, total, ← sum_sub_distrib]
  change ∑ j, f j = v.inc ω
  rw [← sum_subset (subset_univ (univ.image e)) (by
    intro j _ hj
    have hh : ∀ i, e i ≠ j := by simpa using hj
    simp [f, h.fixed j hh]), sum_image e.injective.injOn]
  apply sum_congr rfl
  intro i _
  simp [f, h.old, h.new, v.gain_exact, Visit.credit, c, h.dim]

theorem update_bound {v : Visit} {ω : v.World} {e : v.I ↪ Fin m × Fin S}
    {s t : Sizes m S} (h : Update v ω e s t) (hs : ∀ j, s j ≤ 128 * m) :
    ∀ j, t j ≤ 128 * m := by
  intro j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    have ht : (v.after ω i).card ≤ v.size i := by
      simpa using card_le_univ (v.after ω i)
    rw [h.new]
    exact ht.trans ((h.old i) ▸ hs (e i) : v.size i ≤ 128 * m)
  · rw [h.fixed j (not_exists.mp hj)]
    exact hs j

/-- Run semantics with support counts, without numerical credit assumptions.
On success all pairs have been disclosed. The root starts at full supports. -/
def Run : Tree → Bool → Sizes m S → Prop
  | .stop success, _, s => success = true → ∀ j, s j = 1
  | .visit v next, free, s =>
      v.favorable ∧ (free = true → v.fresh) ∧
      ∃ e : v.I ↪ Fin m × Fin S, ∀ ω, ∃ t : Sizes m S,
        Update v ω e s t ∧ Run (next ω) (decide (v.passes ω)) t
  | .mix p left right, free, s =>
      0 ≤ p ∧ p ≤ 1 ∧ Run left free s ∧ Run right free s

theorem valid_of_run (hm : 0 < m) (t : Tree) (free : Bool) (s : Sizes m S)
    (hs : ∀ j, s j ≤ 128 * m) (ht : t.Run free s) :
    Valid ((m:ℝ) * S) t free (total s) := by
  induction t generalizing free s with
  | stop ok =>
    rw [Run] at ht
    rw [Valid]
    split
    · exact (total_final hm (ht ‹_›)).ge
    · exact total_nonneg hm hs
  | mix p left right il ir =>
    rw [Run] at ht
    rw [Valid]
    exact ⟨ht.1, ht.2.1, il _ _ hs ht.2.2.1, ir _ _ hs ht.2.2.2⟩
  | visit v next ih =>
    rw [Run] at ht
    rw [Valid]
    obtain ⟨hf, hk, e, hh⟩ := ht
    refine ⟨hf, hk, fun ω => ?_⟩
    obtain ⟨u, hu, hn⟩ := hh ω
    rw [← update_total hu]
    exact ih ω _ u (update_bound hu hs) hn

/-- The accounting lower bound for support updates. The success assumption is
on the probability of reaching a successful leaf, which requires disclosure of
all mS pairs. No lower bound on credit or expected visit count is assumed. -/
theorem run_query_lower_bound (hm : 0 < m) (t : Tree) (Q : ℝ)
    (ht : Run (m := m) (S := S) t false (fun _ => 128 * m))
    (hs : 2 / 3 ≤ t.success) (hq : t.calls false ≤ Q + 1) :
    (m:ℝ) * S ≤ 45 * (Q + 1) := by
  have hv := valid_of_run hm t _ _ (fun _ => le_rfl) ht
  rw [total_initial hm] at hv
  exact query_lower_bound t m S Q hv hs hq

/-- Arbitrary success probability. This holds pointwise in any fixed external
random tape whose conditional experiment is a finite tree. -/
theorem run_disclosure {m S : ℕ} (hm : 0 < m) (t : Tree) (Q : ℝ)
    (ht : Run (m := m) (S := S) t false (fun _ => 128 * m))
    (hq : t.calls false ≤ Q + 1) :
    t.success * (m:ℝ) * S ≤ 30 * (Q + 1) := by
  have hv := valid_of_run hm t _ _ (fun _ => le_rfl) ht
  rw [total_initial hm] at hv
  have hh := accounting _ _ _ _ hv
  simp only [Bool.false_eq_true, ↓reduceIte] at hh
  linarith

/-! ## Averaging over external tapes -/

open MeasureTheory
open scoped ENNReal

/-- If each fixed input has finite expected stopping time, almost every tape
has a common finite time bound across all inputs in the finite family.
This bound is allowed to vary with the tape. -/
theorem finite_depth_ae {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [Nonempty J]
    (ν : Measure Ω) (time : J → Ω → ℝ≥0∞) (hm : ∀ j, Measurable (time j))
    (hf : ∀ j, (∫⁻ a, time j a ∂ν) ≠ ⊤) :
    ∀ᵐ a ∂ν, ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ j, time j a ≤ B := by
  have hh : ∀ᵐ a ∂ν, ∀ j, time j a < ⊤ :=
    ae_all_iff.mpr (fun j => ae_lt_top (hm j) (hf j))
  refine hh.mono ?_
  intro a ha
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun j => time j a) univ_nonempty
  exact ⟨time k a, ha k, fun j => hk j (mem_univ j)⟩

/-- Average over an arbitrary external random tape using Lebesgue integration.
A finite conditional tree is required only almost everywhere. The tree depth
and the conditional mean query count may be unbounded across tapes. -/
theorem randomized_disclosure {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {m S : ℕ} (hm : 0 < m)
    (t : Ω → Tree) (q : Ω → ℝ) (p Q : ℝ) (hQ : 0 ≤ Q)
    (ht : ∀ᵐ a ∂ν, Run (m := m) (S := S) (t a) false (fun _ => 128*m) ∧
      0 ≤ q a ∧ (t a).calls false ≤ q a + 1)
    (hp : ENNReal.ofReal p ≤ ∫⁻ a, ENNReal.ofReal (t a).success ∂ν)
    (hq : (∫⁻ a, ENNReal.ofReal (q a) ∂ν) ≤ ENNReal.ofReal Q) :
    (m:ℝ) * S * p ≤ 30 * (Q + 1) := by
  let P := fun a => ENNReal.ofReal (t a).success
  let C := fun a => ENNReal.ofReal (q a)
  let N := (m:ℝ) * S
  have hn : (0:ℝ) ≤ N := by unfold N; positivity
  have h : ∀ᵐ a ∂ν, ENNReal.ofReal N * P a ≤
      ENNReal.ofReal 30 * (C a + ENNReal.ofReal 1) := by
    refine ht.mono ?_
    rintro a ⟨hr, hq₀, hc⟩
    have hu := run_disclosure hm (t a) (q a) hr hc
    have he : N * (t a).success ≤ 30 * (q a + 1) := by unfold N; linarith
    have hh := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 30),
      ENNReal.ofReal_add hq₀ (by norm_num)] at hh
    exact hh
  have hmean := lintegral_mono_ae h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at hmean
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 30 * (Q + 1))).mp
  rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 30),
      ENNReal.ofReal_add hQ (by norm_num)]
  exact (mul_le_mul_left' hp _).trans (hmean.trans
    (mul_le_mul_left' (add_le_add_right hq _) _))

theorem randomized_query_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {m S : ℕ} (hm : 0 < m)
    (t : Ω → Tree) (q : Ω → ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (ht : ∀ᵐ a ∂ν, Run (m := m) (S := S) (t a) false (fun _ => 128*m) ∧
      0 ≤ q a ∧ (t a).calls false ≤ q a + 1)
    (hp : ENNReal.ofReal (2/3) ≤ ∫⁻ a, ENNReal.ofReal (t a).success ∂ν)
    (hq : (∫⁻ a, ENNReal.ofReal (q a) ∂ν) ≤ ENNReal.ofReal Q) :
    (m:ℝ) * S ≤ 45 * (Q + 1) := by
  linarith [randomized_disclosure ν hm t q (2/3) Q hQ ht hp hq]

end Tree
end Feasibility.Disclosure
