import Feasibility.FreeBudget
import Feasibility.BoxUpper

/-!
# Unrestricted query complexity for feasibility

The list returned by logSearch contains the point and the reply label
from the same call. No calls are used when reading off the output.
-/
noncomputable section
namespace Feasibility.Free
open Reductions Profile
open scoped RealInnerProductSpace
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι] {Y : Type*}
    {D r R : ℝ} {S : Set (V d)} {O : V d → Option (V d)}

theorem search_label (F : V d → V d × Y) (o : V d) (k : ℕ) (P : Data d ι) :
    ∀ a ∈ search F o k P, a.2 = (F a.1).2 := by
  induction k generalizing ι with
  | zero => simp [search]
  | succ k ih =>
    rw [search]
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ht
    · rfl
    · split at ht
      · contradiction
      · exact ih _ _ ht

theorem label (F : V d → V d × Y) (o : V d) (D r : ℝ) :
    ∀ a ∈ logSearch F o D r, a.2 = (F a.1).2 := by
  unfold logSearch
  dsimp only
  split
  · exact search_label _ _ _ _
  · simp

theorem log_count (F : V d → V d × Y) (o : V d) (D : ℝ)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r) :
    ((logSearch F o D r).length : ℝ) ≤
      (100*C/gain+1)*(1+cost (Fintype.card d) (D^2/r^2)) :=
  (Nat.cast_le.mpr (search_spec F o D hn hr).1).trans (budget_le hn (by positivity))

omit [DecidableEq d] in
def valid (S : Set (V d)) (O : V d → Option (V d)) : Prop :=
  ∀ q, (O q = none ∧ q ∈ S) ∨ ∃ a, O q = some a ∧ ‖a‖ = 1 ∧ ∀ u ∈ S, 0 ≤ ⟪a,u-q⟫

def reply (O : V d → Option (V d)) (q : V d) : V d × Bool :=
  match O q with
  | none => (0,true)
  | some a => (a,false)

def decideBall (O : V d → Option (V d)) (o : V d) (D r : ℝ) : Option (V d) × ℕ :=
  let L := logSearch (reply O) o D r
  ((L.find? Prod.snd).map Prod.fst,L.length)

/-- A returned point is in S. Failure rules out any r-ball in S
with center within D of the public origin o. -/
theorem separation (hO : valid S O) (o : V d) (D : ℝ)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r) :
    let p := decideBall O o D r
    ((∃ u, p.1 = some u ∧ u ∈ S) ∨
      (p.1 = none ∧ ¬ ∃ z, ‖z-o‖ ≤ D ∧ ∀ u, ‖u-z‖ ≤ r → u ∈ S)) ∧
    (p.2 : ℝ) ≤ (100*C/gain+1)*(1+cost (Fintype.card d) (D^2/r^2)) := by
  let L := logSearch (reply O) o D r
  refine ⟨?_,log_count (reply O) o D hn hr⟩
  unfold decideBall
  dsimp only
  cases he : L.find? Prod.snd with
  | some a =>
    left
    refine ⟨a.1,rfl,?_⟩
    have hh := List.find?_some he
    rw [label _ _ _ _ a (List.mem_of_find?_eq_some he)] at hh
    rcases hO a.1 with h|⟨b,hb,_⟩
    · exact h.2
    · simp [reply,hb] at hh
  | none =>
    right
    refine ⟨rfl,?_⟩
    rintro ⟨z,hz,hball⟩
    apply (search_spec (reply O) o D hn hr).2 z hz
    intro a ha
    rcases hO a.1 with ⟨h,_⟩|⟨b,hb,hunit,hsep⟩
    · exact False.elim ((List.find?_eq_none.mp he a ha)
        ((label _ _ _ _ a ha).trans (by simp [reply,h])))
    · simp only [reply,hb]
      exact ⟨hunit,ball_margin hr.le hunit (fun u hu => hsep _ (hball u hu))⟩

/-- All containing boxes, including the boundary R = r. -/
theorem box {n : ℕ} {S : Set (V (Fin n))} {O : V (Fin n) → Option (V (Fin n))}
    (hn : 0 < n) (hr : 0 < r) (hR : r ≤ R)
    (hO : valid S O) (hbox : ∀ u ∈ S, Separation.Box.inside R u) :
    let p := decideBall O 0 (Box.radius n R r) r
    ((∃ u, p.1 = some u ∧ u ∈ S) ∨
      (p.1 = none ∧ ¬ ∃ z, ∀ u, ‖u-z‖ ≤ r → u ∈ S)) ∧
    (p.2 : ℝ) ≤ (100*C/gain+1)*(1+n*Real.log (1+((R-r)/r)^2)) := by
  have hp : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  obtain ⟨h,hc⟩ := separation hO 0 (Box.radius n R r) hp hr
  rw [Fintype.card_fin,Box.profile hn] at hc
  refine ⟨?_,hc⟩
  rcases h with h | ⟨he,h⟩
  · exact Or.inl h
  · refine Or.inr ⟨he,?_⟩
    rintro ⟨z,hz⟩
    exact h ⟨z,by rw [sub_zero]; exact Box.center hr hR hbox hz,hz⟩

end Feasibility.Free
