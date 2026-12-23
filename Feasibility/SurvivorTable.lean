import Feasibility.FixedReplay

/-!
# Finite support of an adversarial block

An extension may specify oracle replies even at points never reached.
Discard these entries on a completed block. On a terminal failure the
extra rejection of the proposed answer must be retained.
-/

namespace Feasibility.FixedReplay
variable {X S : Type*} {step : S → Action X S} {T U : Table X}
  {s t : S} {a b : ℕ}

theorem Recorded.footprint (h : Recorded step U s t a b) :
    ∃ L : Finset X, L.card ≤ b ∧ ∀ V : Table X, (∀ w ∈ L, V w = U w) →
      Recorded step V s t a b := by
  classical
  induction h with
  | empty => exact ⟨∅, by simp, fun _ _ => .empty⟩
  | scalar _ hstep ih =>
    obtain ⟨L,hL,hr⟩ := ih
    exact ⟨L,hL,fun V hv => .scalar (hr V hv) hstep⟩
  | @ask s w k a b c _ hstep hreply ih =>
    obtain ⟨L,hL,hr⟩ := ih
    refine ⟨insert w L,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hL),?_⟩
    exact fun V hv => .ask (hr V fun x hx => hv x (Finset.mem_insert_of_mem hx)) hstep
      ((hv w (Finset.mem_insert_self _ _)).trans hreply)

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem Recorded.prune {k : ℕ} {P : Set X} {ε : ℝ} (h : Recorded step U s t a b)
    (ht : Small T k) (he : Extends U T) (hu : Compatible U P ε) :
    ∃ V, Extends V T ∧ Compatible V P ε ∧ Recorded step V s t a b ∧ Small V (k+b) := by
  classical
  obtain ⟨L,hL,hr⟩ := h.footprint
  obtain ⟨R,hR,hT⟩ := ht
  let V : Table X := fun w => if w ∈ R ∪ L then U w else none
  have sub (w : X) (c : Cut X) (hw : V w = some c) : w ∈ R ∪ L := by
    by_contra H
    unfold V at hw
    rw [if_neg H] at hw
    contradiction
  have eq (w : X) (hw : w ∈ R ∪ L) : V w = U w := if_pos hw
  refine ⟨V,fun w c hw => (eq w (Finset.mem_union_left _ (hT w c hw))).trans (he w c hw),
    fun w c hw => hu w c ((eq w (sub w c hw)).symm.trans hw),
    hr V fun w hw => eq w (Finset.mem_union_right _ hw),R ∪ L,?_,sub⟩
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hR hL)

end Feasibility.FixedReplay
