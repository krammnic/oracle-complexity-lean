import Feasibility.EfficientBudget
import Feasibility.FreeOraclesAudit

/-!
# Bounded search driven by actual edits

This variant reads a direction at each iteration. The priority controller
can ignore the direction for a correction or a deletion. Reading it
eagerly keeps the same iteration and query bounds. No oracle is called
when consulting the saved labels.
-/

noncomputable section
namespace Feasibility.Efficient
open Edits.Controller
open Free (V unpack Access audit)
open scoped RealInnerProductSpace

variable {d : Type} [Fintype d] [DecidableEq d] {l : d → ℝ} {Y A : Type}

/-- Online state accompanying the controller's board. -/
structure Engine (l : d → ℝ) where
  Mem : ℕ → Board l 0 → Type
  start : Mem 0 (empty l)
  drive : ∀ t B, Mem t B → Driver 1 B (Mem (t+1))

abbrev Factory (d : Type) [Fintype d] [DecidableEq d] := ∀ l : d → ℝ, (∀ j, 0 < l j) → Engine l

def exact : Factory d := fun _ hl =>
  ⟨fun _ _ => Unit,(),fun _ B _ => simple hl exactSolver 1 B⟩

structure Cursor (E : Engine l) where
  t : ℕ
  B : Board l 0
  mem : E.Mem t B

def first (E : Engine l) : Cursor E := ⟨0,empty l,E.start⟩

open Classical in
def probe (a : V d) : Reply d := if h : (⇑a) = 0 then .done else .insert (⇑a) h

variable {E : Engine l} (hl : ∀ j, 0 < l j)

def next (P : Cursor E) (a : V d) : Option (Cursor E) :=
  match advanceWith hl one_pos (le_refl 0) (fun _ _ => probe a) P.B (E.drive P.t P.B P.mem) with
  | .done _ => none
  | .next B _ _ mem _ => some ⟨P.t+1,B,mem⟩

def point (o : V d) (P : Cursor E) := o + unpack P.B.S.X

theorem next_valid {P : Cursor E} {a z o : V d} {r : ℝ}
    (hv : Valid hl 1 (le_refl 0) (⇑(z-o)) (margin r) (some 1) P.t P.B)
    (hr : 0 < r) (hu : ‖a‖ = 1) (hm : r ≤ ⟪a,z - point o P⟫) :
    ∃ Q, next hl P a = some Q ∧ Q.t = P.t+1 ∧
      Valid hl 1 (le_refl 0) (⇑(z-o)) (margin r) (some 1) Q.t Q.B := by
  have hn : (⇑a) ≠ 0 := by
    intro he
    have ha : a = 0 := by ext i; exact congrFun he i
    rw [ha,norm_zero] at hu
    exact zero_ne_one hu
  have hp : probe a = .insert (⇑a) hn := dif_neg hn
  unfold next
  cases advanceWith hl one_pos (le_refl 0) (fun _ _ => probe a) P.B (E.drive P.t P.B P.mem) with
  | done h => rw [hp] at h; contradiction
  | next B asks link mem keep =>
    refine ⟨⟨P.t+1,B,mem⟩,rfl,rfl,keep hv fun _ => ?_⟩
    rw [hp]
    simp only [Agrees,margin,Free.dot]
    have he : unpack ((⇑(z-o)) - P.B.S.X) = z - point o P := by
      unfold point
      rw [← sub_sub]
      rfl
    rw [he,show unpack (⇑a) = a from rfl,hu,mul_one]
    exact ⟨hr.le.trans hm,hm⟩

def walk (F : V d → V d × Y) (o : V d) : ℕ → Cursor E → List (V d × Y)
  | 0, _ => []
  | k+1, P =>
    let q := point o P
    let a := F q
    (q,a.2) :: (match next hl P a.1 with
      | none => []
      | some Q => walk F o k Q)

variable (F : V d → V d × Y) (o : V d)

theorem walk_info (k : ℕ) (P : Cursor E) :
    (walk hl F o k P).length ≤ k ∧ ∀ a ∈ walk hl F o k P, a.2 = (F a.1).2 := by
  induction k generalizing P with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk]
    cases next hl P (F (point o P)).1 with
    | none => simp
    | some Q => simpa using ih Q

theorem walk_valid (k : ℕ) (P : Cursor E) {r : ℝ} {z : V d} (hr : 0 < r)
    (hv : Valid hl 1 (le_refl 0) (⇑(z-o)) (margin r) (some 1) P.t P.B)
    (hb : ∀ a ∈ walk hl F o k P, ‖(F a.1).1‖ = 1 ∧ r ≤ ⟪(F a.1).1,z-a.1⟫) :
    ∃ Q : Cursor E, Q.t = P.t+k ∧
      Valid hl 1 (le_refl 0) (⇑(z-o)) (margin r) (some 1) Q.t Q.B := by
  induction k generalizing P with
  | zero => exact ⟨P,rfl,hv⟩
  | succ k ih =>
    rw [walk] at hb
    obtain ⟨hu,hm⟩ := hb _ List.mem_cons_self
    obtain ⟨Q,hQ,ht,hv'⟩ := next_valid hl hv hr hu hm
    rw [hQ] at hb
    obtain ⟨R,hR,hr'⟩ := ih Q hv' (fun a ha => hb a (List.mem_cons_of_mem _ ha))
    exact ⟨R,by omega,hr'⟩

theorem walk_access {allowed : V d → Prop} {act : (V d → A) → V d → V d × Y} {paid : Y → Bool}
    (hs : ∀ q, Access allowed (fun G => (act G q, if paid (act G q).2 then 1 else 0)))
    (k : ℕ) (P : Cursor E) :
    Access allowed (fun G => audit paid (walk hl (act G) o k P)) := by
  induction k generalizing P with
  | zero => simp only [walk]; exact Access.done []
  | succ k ih =>
    let q := point o P
    let tail := fun (a : V d × Y) (G : V d → A) =>
      match next hl P a.1 with
      | none => []
      | some Q => walk hl (act G) o k Q
    have ht (a : V d × Y) : Access allowed (fun G => audit paid (tail a G)) := by
      unfold tail
      cases next hl P a.1 with
      | none => exact Access.done []
      | some Q => exact ih Q
    have hb := (hs q).bind
      (f := fun a G => ((q,a.2) :: tail a G, (audit paid (tail a G)).2))
      (fun a => (ht a).map (fun L => (q,a.2) :: L))
    simp only [walk,audit,List.countP_cons]
    simpa only [audit,Nat.add_comm (if _ then 1 else 0)] using hb

variable (make : Factory d) {D r : ℝ}

def search (make : Factory d) (F : V d → V d × Y) (o : V d) (D r : ℝ) : List (V d × Y) :=
  let n := (Fintype.card d:ℝ)
  let lam := scale / (D^2/n + r^2)
  if h : 0 < lam then
    walk (fun _ => h) F o (cutoffSteps n (D^2/r^2)) (first (make _ (fun _ => h)))
  else []

theorem search_access {allowed : V d → Prop} {act : (V d → A) → V d → V d × Y} {paid : Y → Bool}
    (hs : ∀ q, Access allowed (fun G => (act G q, if paid (act G q).2 then 1 else 0))) (D r : ℝ) :
    Access allowed (fun G => audit paid (search make (act G) o D r)) := by
  unfold search
  dsimp only
  split
  · exact walk_access _ _ hs _ _
  · exact Access.done _

theorem search_spec (D : ℝ) (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r) :
    let L := search make F o D r
    (L.length:ℝ) ≤ factor * (1+Profile.cost (Fintype.card d) (D^2/r^2)) ∧
    (∀ a ∈ L, a.2 = (F a.1).2) ∧
    ∀ z, ‖z-o‖ ≤ D → ¬ ∀ a ∈ L, ‖(F a.1).1‖ = 1 ∧ r ≤ ⟪(F a.1).1,z-a.1⟫ := by
  let lam := scale / (D^2/(Fintype.card d:ℝ)+r^2)
  have hp : 0 < lam := by have := scale_pos; unfold lam; positivity
  unfold search
  dsimp only
  rw [dif_pos hp]
  let P := first (make _ (fun _ => hp))
  obtain ⟨hc,ha⟩ := walk_info (fun _ => hp) F o (cutoffSteps (Fintype.card d) (D^2/r^2)) P
  refine ⟨(Nat.cast_le.mpr hc).trans (cutoff_le (dim_ge_one hn) (by positivity)),ha,?_⟩
  intro z hz hb
  obtain ⟨Q,hQ,hv⟩ := walk_valid (fun _ => hp) F o _ P hr
    (empty_valid (fun _ => hp) (⇑(z-o)) (margin r)) hb
  have hshort := short hp hn hr rfl hz hv
  rw [hQ,show P.t = 0 from rfl,Nat.zero_add] at hshort
  exact (lt_irrefl _ hshort)

end Feasibility.Efficient
