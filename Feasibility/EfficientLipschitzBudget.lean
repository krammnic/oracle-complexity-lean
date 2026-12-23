import Feasibility.EfficientSeparation
import Feasibility.CostDispatch
import Feasibility.ControllerCost
import Feasibility.EfficientLipschitzWork

/-!
# Matching the online budget to the actual search

The terminal cursor follows the very same transition as the labelled
walk. Each list entry represents an edit except possibly the final
terminating probe. The budget is read from the resulting cursor's own
tape. No history needs to be supplied to the algorithm.
-/

noncomputable section
namespace Feasibility.Efficient
open Edits.Controller
open Free (V)
open scoped RealInnerProductSpace

variable {d : Type} [Fintype d] [DecidableEq d] {l : d → ℝ} {Y : Type}
    {E : Engine l} (hl : ∀ j, 0 < l j) (F : V d → V d × Y) (o : V d)

def lastCursor : ℕ → Cursor E → Cursor E
  | 0, P => P
  | k+1, P =>
    match next hl P (F (point o P)).1 with
    | none => P
    | some Q => lastCursor k Q

theorem next_time {P Q : Cursor E} {a : V d} (h : next hl P a = some Q) :
    Q.t = P.t + 1 := by
  unfold next at h
  split at h
  · contradiction
  · simp only [Option.some.injEq] at h
    subst Q
    rfl

theorem lastCursor_count (k : ℕ) (P : Cursor E) :
    let Q := lastCursor hl F o k P
    let L := walk hl F o k P
    P.t + L.length = Q.t ∨ P.t + L.length = Q.t + 1 := by
  induction k generalizing P with
  | zero => simp [lastCursor, walk]
  | succ k ih =>
    dsimp only
    rw [walk, lastCursor]
    cases he : next hl P (F (point o P)).1 with
    | none => simp
    | some Q =>
      have h := ih Q
      have hq := next_time hl he
      simp only [List.length_cons]
      dsimp only at h
      omega

variable (hd : 0 < Fintype.card d) {c : ℝ}

theorem lastCursor_budget (hc : 0 ≤ c) (k : ℕ)
    (P : Cursor (scheduled (levels hd) l hl)) :
    let Q := lastCursor hl F o k P
    let m : Memory 1 (levels hd) (empty l) Q.t Q.B := Q.mem
    Budget 1 (empty l) m.tape hd c Q.t Q.B := by
  let Q := lastCursor hl F o k P
  let m : Memory 1 (levels hd) (empty l) Q.t Q.B := Q.mem
  exact m.budget hd hl (le_refl 0) hc

def ridge (d : Type) [Fintype d] (D r : ℝ) := scale / (D^2 / (Fintype.card d:ℝ) + r^2)

omit [DecidableEq d] in
theorem ridge_pos (D : ℝ) {r : ℝ} (hr : 0 < r) : 0 < ridge d D r := by
  have := scale_pos
  unfold ridge
  positivity

def terminal (D r : ℝ) (h : 0 < ridge d D r) :
    Cursor (scheduled (levels hd) (fun _ : d => ridge d D r) (fun _ => h)) :=
  lastCursor (fun _ => h) F o (cutoffSteps (Fintype.card d) (D^2/r^2))
    (first (scheduled (levels hd) _ (fun _ => h)))

/-- The relation between the unfiltered search length, the actual number
of edits on the terminal tape, and the arithmetic budget of that tape. -/
def SearchBudget (D r c : ℝ) (h : 0 < ridge d D r) : Prop :=
  let L := search (scheduled (levels hd)) F o D r
  let Q := terminal F o hd D r h
  let m : Memory 1 (levels hd) (empty (fun _ : d => ridge d D r)) Q.t Q.B := Q.mem
  L.length ≤ cutoffSteps (Fintype.card d) (D^2/r^2) ∧
    (L.length = Q.t ∨ L.length = Q.t+1) ∧
    Budget 1 (empty (fun _ : d => ridge d D r)) m.tape hd c Q.t Q.B

theorem search_budget (hc : 0 ≤ c) (D : ℝ) {r : ℝ} (hr : 0 < r) :
    SearchBudget F o hd D r c (ridge_pos D hr) := by
  let h := ridge_pos (d:=d) D hr
  let l' := fun _ : d => ridge d D r
  let h' : ∀ i, 0 < l' i := fun _ => h
  let k := cutoffSteps (Fintype.card d) (D^2/r^2)
  let P := first (scheduled (levels hd) l' h')
  have he : search (scheduled (levels hd)) F o D r = walk h' F o k P := by
    unfold search
    dsimp only
    split
    · rfl
    · rename_i h'
      exact False.elim (h' h)
  unfold SearchBudget
  rw [he]
  refine ⟨(walk_info h' F o k P).1, ?_, lastCursor_budget h' F o hd hc k P⟩
  have ht := lastCursor_count h' F o k P
  simpa only [show P.t = 0 by rfl, zero_add] using ht

/-- One theorem for the complete scheduled comparison-ball search,
including the worst-case work of the actual trace. -/
theorem scheduled_search (hc : 0 ≤ c) (D : ℝ) {r : ℝ} (hr : 0 < r) :
    let L := search (scheduled (levels hd)) F o D r
    SearchBudget F o hd D r c (ridge_pos D hr) ∧
    (L.length:ℝ) ≤ factor * (1+Profile.cost (Fintype.card d) (D^2/r^2)) ∧
    (∀ a ∈ L, a.2 = (F a.1).2) ∧
    ∀ z, ‖z-o‖ ≤ D → ¬ ∀ a ∈ L, ‖(F a.1).1‖ = 1 ∧ r ≤ ⟪(F a.1).1,z-a.1⟫ :=
  ⟨search_budget F o hd hc D hr, search_spec F o (scheduled (levels hd)) D
    (by exact_mod_cast hd) hr⟩

section Objectives
open Free (approximate exactOracle assess Access)
open Reductions FreeLipschitz

variable {D G δ τ η μ : ℝ} {y : V d} {f : V d → ℝ} {oracle : V d → ℝ × V d}

/-- All guarded restarts use the same dimension-dependent depth. This
quantifies over arbitrary new origins and radii, so it also applies when
the previous objective responses determine the new origin. -/
def GuardedBudget (oracle : V d → ℝ × V d) (D c : ℝ) : Prop :=
  ∀ (o : V d) (B r : ℝ) (hr : 0 < r),
    SearchBudget (assess oracle D) o hd B r c (ridge_pos B hr)

theorem scheduled_inexact (hc : 0 ≤ c) (hF : approximate f D τ η oracle)
    (hf : Regular f G D) (hy : ‖y‖ ≤ D) (hG : 0 ≤ G) (hδ : 0 < δ) :
    let make : Factory d := scheduled (levels hd)
    let p := ordinary make oracle D G δ
    let k := ordinarySteps make oracle D G δ
    Access (fun q : V d => ‖q‖ ≤ D) (fun H => ordinary make H D G δ) ∧
    GuardedBudget hd oracle D c ∧
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ + τ + 2*η ∧ p.2 ≤ k ∧
      (k : ℝ) ≤ 4*factor*(1+Profile.cost (Fintype.card d) ((G*D/δ)^2)) :=
  ⟨ordinary_access _ _ _ _, fun o B _ hr => search_budget _ o hd hc B hr,
    inexact_iterations _ hF hf hy (by exact_mod_cast hd) hG hδ⟩

theorem scheduled_lipschitz (hc : 0 ≤ c) (hF : exactOracle f D oracle)
    (hf : Regular f G D) (hy : ‖y‖ ≤ D) (hG : 0 ≤ G) (hδ : 0 < δ) :
    let make : Factory d := scheduled (levels hd)
    let p := ordinary make oracle D G δ
    let k := ordinarySteps make oracle D G δ
    Access (fun q : V d => ‖q‖ ≤ D) (fun H => ordinary make H D G δ) ∧
    GuardedBudget hd oracle D c ∧
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧ p.2 ≤ k ∧
      (k : ℝ) ≤ 4*factor*(1+Profile.cost (Fintype.card d) ((G*D/δ)^2)) := by
  simpa only [add_zero, mul_zero] using scheduled_inexact hd hc hF.approx hf hy hG hδ

theorem scheduled_strong (hcost : 0 ≤ c) (hF : exactOracle f D oracle)
    (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u)
    (hμ : 0 < μ) (hG : 0 < G) (hcond : μ*D ≤ G/2) (hδ : 0 < δ) :
    let make : Factory d := scheduled (levels hd)
    let n := (Fintype.card d : ℝ)
    let p := runCount (solve make oracle D G) n D G μ δ
    let q := runCount (solveSteps make oracle D G) n D G μ δ
    Access (fun x : V d => ‖x‖ ≤ D) (fun H => runCount (solve make H D G) n D G μ δ) ∧
    GuardedBudget hd oracle D c ∧
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧ p.1 = q.1 ∧ p.2 ≤ q.2 ∧
      (q.2 : ℝ) ≤ 200*factor*(1+Profile.cost n (min ((G*D/δ)^2) (G^2/(μ*δ)))) :=
  ⟨strong_access _ _ _ _ _, fun o B _ hr => search_budget _ o hd hcost B hr,
    strong_iterations _ hF hf hy hc hmin hμ hG hcond hδ hd⟩

end Objectives
/-- At a price covering a scalar operation the terminal tape also
accounts for integer quota search and diagonal startup. Every charge is
attached to the actual controller states traversed by this search. -/
theorem scheduled_full_search (hc : 1 ≤ c) (D : ℝ) {r : ℝ} (hr : 0 < r) :
    let L := search (scheduled (levels hd)) F o D r
    let Q := terminal F o hd D r (ridge_pos D hr)
    let m : Memory 1 (levels hd) (empty (fun _ : d => ridge d D r)) Q.t Q.B := Q.mem
    SearchBudget F o hd D r c (ridge_pos D hr) ∧
    Accounted 1 (empty (fun _ : d => ridge d D r)) m.tape hd hc Q.t Q.B ∧
    (∀ u, m.tape.reserved hd c u ≤ m.tape.H.slot (levels hd) u
      (30 * Schedule.coeff c Tape.rowFactor) (Fintype.card d)) ∧
    (L.length:ℝ) ≤ factor * (1+Profile.cost (Fintype.card d) (D^2/r^2)) ∧
    (∀ a ∈ L, a.2 = (F a.1).2) ∧
    ∀ z, ‖z-o‖ ≤ D → ¬ ∀ a ∈ L, ‖(F a.1).1‖ = 1 ∧ r ≤ ⟪(F a.1).1,z-a.1⟫ := by
  let Q := terminal F o hd D r (ridge_pos D hr)
  let m : Memory 1 (levels hd) (empty (fun _ : d => ridge d D r)) Q.t Q.B := Q.mem
  obtain ⟨ha,hb⟩ := scheduled_search F o hd (zero_le_one.trans hc) D hr
  obtain ⟨_,he,hs⟩ := m.full_budget hd (fun _ => ridge_pos D hr) (le_refl 0) hc
  exact ⟨ha,he,hs,hb⟩

end Feasibility.Efficient
