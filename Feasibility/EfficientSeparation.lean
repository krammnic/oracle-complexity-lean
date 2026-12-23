import Feasibility.EfficientSearch
import Feasibility.ControllerOnline

/-!
# Separation by the bounded edit loop

The scheduled implementation instantiates the generic driver with the
online inverse-maintenance state. The depth is set before the oracle.
-/

noncomputable section
namespace Feasibility.Efficient
open Edits.Controller Reductions Profile
open Free (V Access valid reply)

variable {d : Type} [Fintype d] [DecidableEq d] {D r R : ℝ}
  {S : Set (V d)} {O : V d → Option (V d)}

def scheduled (J : ℕ) : Factory d :=
  fun l hl => ⟨Memory 1 J (empty l), start 1 J (empty l) rfl, online hl (le_refl 0) 1 J (empty l)⟩

def decideBall (make : Factory d) (O : V d → Option (V d)) (o : V d) (D r : ℝ) :
    Option (V d) × ℕ :=
  let L := search make (reply O) o D r
  ((L.find? Prod.snd).map Prod.fst,L.length)

theorem separation_access (make : Factory d) (o : V d) (D r : ℝ) :
    Access (fun _ => True) (fun O => decideBall make O o D r) := by
  have hh := search_access o make (act := reply (d:=d)) (paid := fun _ => true)
    (allowed := fun _ => True)
    (fun q => Access.one (allowed:=fun _ : V d => True) q trivial (fun a : Option (V d) => match a with
      | none => (0,true)
      | some v => (v,false))) D r
  have hb := hh.map (fun L => (L.find? Prod.snd).map Prod.fst)
  simpa only [Free.audit,List.countP_true,decideBall] using hb

theorem separation (make : Factory d) (hO : valid S O) (o : V d) (D : ℝ)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r) :
    let p := decideBall make O o D r
    ((∃ u, p.1 = some u ∧ u ∈ S) ∨
      (p.1 = none ∧ ¬ ∃ z, ‖z-o‖ ≤ D ∧ ∀ u, ‖u-z‖ ≤ r → u ∈ S)) ∧
    (p.2 : ℝ) ≤ factor*(1+cost (Fintype.card d) (D^2/r^2)) := by
  obtain ⟨hc,ha,hbad⟩ := search_spec (reply O) o make D hn hr
  let L := search make (reply O) o D r
  refine ⟨?_,hc⟩
  unfold decideBall
  dsimp only
  cases he : L.find? Prod.snd with
  | some a =>
    left
    refine ⟨a.1,rfl,?_⟩
    have hh := List.find?_some he
    rw [ha a (List.mem_of_find?_eq_some he)] at hh
    rcases hO a.1 with h|⟨b,hb,_⟩
    · exact h.2
    · simp [reply,hb] at hh
  | none =>
    right
    refine ⟨rfl,?_⟩
    rintro ⟨z,hz,hball⟩
    apply hbad z hz
    intro a hmem
    rcases hO a.1 with ⟨h,_⟩|⟨b,hb,hunit,hsep⟩
    · exact False.elim ((List.find?_eq_none.mp he a hmem)
        ((ha a hmem).trans (by simp [reply,h])))
    · simp only [reply,hb]
      exact ⟨hunit,ball_margin hr.le hunit (fun u hu => hsep _ (hball u hu))⟩

theorem box {n : ℕ} {S : Set (V (Fin n))} {O : V (Fin n) → Option (V (Fin n))}
    (J : ℕ) (hn : 0 < n) (hr : 0 < r) (hR : r ≤ R)
    (hO : valid S O) (hbox : ∀ u ∈ S, Separation.Box.inside R u) :
    let p := decideBall (scheduled J) O 0 (Box.radius n R r) r
    ((∃ u, p.1 = some u ∧ u ∈ S) ∨
      (p.1 = none ∧ ¬ ∃ z, ∀ u, ‖u-z‖ ≤ r → u ∈ S)) ∧
    (p.2 : ℝ) ≤ factor*(1+n*Real.log (1+((R-r)/r)^2)) := by
  have hp : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  obtain ⟨h,hc⟩ := separation (scheduled J) hO 0 (Box.radius n R r) hp hr
  rw [Fintype.card_fin,Box.profile hn] at hc
  refine ⟨?_,hc⟩
  rcases h with h | ⟨he,h⟩
  · exact Or.inl h
  · refine Or.inr ⟨he,?_⟩
    rintro ⟨z,hz⟩
    exact h ⟨z,by rw [sub_zero]; exact Box.center hr hR hbox hz,hz⟩

end Feasibility.Efficient
