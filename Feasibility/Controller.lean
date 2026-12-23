import Feasibility.ControllerRows
import Feasibility.CostReferenceLink

/-!
# A deterministic controller with fixed-length recentering

The problem-specific callback only runs when the priority test reaches the
problem rule. Neither the choice of edit nor the new center depends on the
comparison point. The model selector can always use the exact metric.
-/
noncomputable section
namespace Feasibility.Edits.Controller
open Matrix Determinant Progress Endpoint Center
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d] {ι κ : Type} [Fintype ι] [Fintype κ]
    {p n : ℕ} {l : d → ℝ} {U A : ℝ} {v : d → ℝ} {δ : (d → ℝ) → ℝ} {b : Option ℝ}

structure Board (l : d → ℝ) (A : ℝ) where
  p : ℕ
  S : State d (Fin p)
  N : Matrix (Fin p) d ℝ
  center : S.Centered l N A
  space : (p : ℝ) * β ≤ Fintype.card d + β

inductive Reply (d : Type*) where
  | done
  | lower
  | insert (a : d → ℝ) (ha : a ≠ 0)

abbrev Policy (d : Type*) := (d → ℝ) → ℝ → Reply d

/-- A quantitative comparison margin may depend on the normal. A prescribed
constant cap is permitted precisely when the problem never lowers it. -/
def Agrees (v : d → ℝ) (δ : (d → ℝ) → ℝ) (b : Option ℝ) (X : d → ℝ) : Reply d → Prop
  | .done => True
  | .lower => b = none
  | .insert a _ => 0 ≤ a ⬝ᵥ (v-X) ∧ δ a ≤ a ⬝ᵥ (v-X)

structure Extra (v : d → ℝ) (δ : (d → ℝ) → ℝ) (b : Option ℝ)
    (S : State d ι) (N : Matrix ι d ℝ) : Prop where
  margin : ∀ i, S.ρ i + δ (N i) ≤ S.slackAt N v i
  fixed : ∀ t, b = some t → S.capAt v = t

variable (hl : ∀ j, 0 < l j) (U : ℝ) (hA : 0 ≤ A)

structure Valid (v : d → ℝ) (δ : (d → ℝ) → ℝ) (b : Option ℝ)
    (n : ℕ) (B : Board l A) : Prop where
  run : Run hl U hA v n B.S B.N
  extra : Extra v δ b B.S B.N
  count : B.p ≤ n

/-- The request for the new metric changes at most one row. The comparisons
for a correction concern the reference slacks, so the actual slacks entering
this request are unaffected. -/
inductive Change : {p : ℕ} → Matrix (Fin p) d ℝ → (Fin p → ℝ) →
    {ι : Type} → Matrix ι d ℝ → (ι → ℝ) → Type _
  | same {p : ℕ} {N : Matrix (Fin p) d ℝ} {s : Fin p → ℝ} {ι : Type}
      (e : ι ≃ Fin p) : Change N s (reRows e N) (s ∘ e)
  | drop {p : ℕ} {N : Matrix (Fin (p+1)) d ℝ} {s : Fin (p+1) → ℝ}
      (i : Fin (p+1)) : Change N s (kept N i) (s ∘ i.succAbove)
  | append {p : ℕ} {N : Matrix (Fin p) d ℝ} {s : Fin p → ℝ}
      (a : d → ℝ) (x : ℝ) : Change N s (attach N a) (extend s x)

/-- This relation exposes the actual requested metric and recentering result
to the scheduling proof. -/
inductive Link (U : ℝ) (B : Board l A) : Board l A → Prop
  | edit {ι : Type} [Fintype ι] {N : Matrix ι d ℝ} {S T : State d ι} {M : Matrix d d ℝ}
      {p : ℕ} (e : Fin p ≃ ι) (change : Change B.N B.S.s N S.s)
      (result : Result S l N U A M T)
      (hc : (reState e T).Centered l (reRows e N) A)
      (space : (p : ℝ) * β ≤ Fintype.card d + β) :
      Link U B ⟨p, reState e T, reRows e N, hc, space⟩

/-- An ordinary iteration has at most one problem callback. -/
inductive Turn (f : Policy d) (B : Board l A) (Aux : Board l A → Type*) where
  | done (stop : f B.S.X B.S.h = .done)
  | next (C : Board l A) (asks : Bool) (link : Link U B C) (save : Aux C)
      (preserve : ∀ {v δ b n}, Valid hl U hA v δ b n B →
        (asks = true → Agrees v δ b B.S.X (f B.S.X B.S.h)) →
        Valid hl U hA v δ b (n+1) C)

abbrev Solver (d : Type*) [Fintype d] :=
  ∀ K : Matrix d d ℝ, K.PosDef → {M : Matrix d d ℝ // Model K M}

def exactSolver : Solver d := fun K hK => ⟨K, Model.self hK⟩

variable {U} {hl hA}

omit [Fintype ι] [Fintype κ] [DecidableEq d] in
theorem Extra.reorder {S : State d ι} {N : Matrix ι d ℝ}
    (h : Extra v δ b S N) (e : κ ≃ ι) :
    Extra v δ b (reState e S) (reRows e N) :=
  ⟨fun i => h.margin (e i), h.fixed⟩

omit [DecidableEq d] in
theorem expose_extra (S : State d (Fin (p+1))) (N : Matrix (Fin (p+1)) d ℝ)
    (i : Fin (p+1)) (h : Extra v δ b S N) :
    Extra v δ b
      (addRow (rest S i) (S.ρ i) (S.r i) (S.s i) (S.shift i) (S.reference i) (S.slack i))
      (attach (kept N i) (N i)) := by
  rw [← expose_state, ← expose_rows]
  exact h.reorder _

theorem Extra.move {S T : State d ι} {N : Matrix ι d ℝ} {M : Matrix d d ℝ}
    (h : Extra v δ b S N) (ht : Trajectory S N l A M T) : Extra v δ b T N := by
  constructor
  · rw [ht.shift, ht.slackAt v]
    exact h.margin
  · rw [ht.capAt v]
    exact h.fixed

theorem centered_reorder {S : State d ι} {N : Matrix ι d ℝ}
    (hc : S.Centered l N A) (e : κ ≃ ι) :
    (reState e S).Centered l (reRows e N) A := by
  unfold State.Centered reState
  dsimp only
  rw [reGrad, reMetric]
  exact hc

/-- Model and continuation for a particular metric request. The continuation
stores the state of the inverse-maintenance algorithm. -/
structure Plan (U : ℝ) (Aux : Board l A → Type*) (S : State d ι) (N : Matrix ι d ℝ) where
  M : Matrix d d ℝ
  good : Model (base S l N A) M
  save : ∀ {T : State d ι} {p : ℕ} (e : Fin p ≃ ι),
    Result S l N U A M T →
    ∀ (hc : (reState e T).Centered l (reRows e N) A)
      (space : (p : ℝ) * β ≤ Fintype.card d + β),
    Aux ⟨p, reState e T, reRows e N, hc, space⟩

abbrev Driver (U : ℝ) (B : Board l A) (Aux : Board l A → Type*) :=
  ∀ {ι : Type} [Fintype ι] (S : State d ι) (N : Matrix ι d ℝ),
    Change B.N B.S.s N S.s → RefEdit (slackRows B.N B.S.r) (slackRows N S.r) →
    ((Fintype.card ι : ℝ) * β ≤ Fintype.card d + β) →
    Plan U Aux S N

def simple (hl : ∀ j, 0 < l j) (solver : Solver d) (U : ℝ) (B : Board l A) :
    Driver U B (fun _ => Unit) := fun S N _ _ _ =>
  let m := solver (base S l N A) (base_pos hl S N A)
  ⟨m.1, m.2, fun _ _ _ _ => ()⟩

/-- Recenter with the explicit recurrence. Existence from the local estimate
is used only for proof fields. No choice of a new position is required. -/
def finish (hl : ∀ j, 0 < l j) (hA : 0 ≤ A)
    {f : Policy d} {B : Board l A} {Aux : Board l A → Type*} (driver : Driver U B Aux)
    {O : State d κ} {F : Matrix κ d ℝ} {S : State d ι} {N : Matrix ι d ℝ}
    (step : Step O F S N l U A) (e : Fin p ≃ ι) (asks : Bool)
    (space : (p : ℝ) * β ≤ Fintype.card d + β) (size : p ≤ B.p + 1)
    (change : Change B.N B.S.s N S.s)
    (ref : RefEdit (slackRows B.N B.S.r) (slackRows N S.r))
    (carry : ∀ {v δ b n}, Valid hl U hA v δ b n B →
      (asks = true → Agrees v δ b B.S.X (f B.S.X B.S.h)) →
      Extra v δ b S N ∧ ∀ {M T}, Trajectory S N l A M T → Run hl U hA v (n+1) T N) :
    Turn hl U hA f B Aux := by
  let m := driver S N change ref (by rw [← Fintype.card_congr e, Fintype.card_fin]; exact space)
  have result := step m.M m.good
  have legal : Local S N (iter S l N A m.M steps) := by
    obtain ⟨_, h, _⟩ := result
    exact h.legal steps
  let T := moved S N (iter S l N A m.M steps) legal
  have ht : Trajectory S N l A m.M T :=
    ⟨m.good, rfl, rfl, rfl, rfl, rfl, moved_slack legal, moved_affine legal, moved_cap legal⟩
  have hr : Result S l N U A m.M T := by
    obtain ⟨_, h, _⟩ := result
    rw [ht.unique (trajectory m.good h)]
    exact h
  refine .next ⟨p, reState e T, reRows e N, centered_reorder hr.centered e, space⟩ asks
    (.edit e change hr _ _) (m.save e hr _ _) ?_
  intro v δ b n prior ok
  obtain ⟨extra, run⟩ := carry prior ok
  exact ⟨(run ht).reorder e, (extra.move ht).reorder e,
    size.trans (Nat.succ_le_succ prior.count)⟩

/-- The active list grows only on insertion. Corrections restore the
distinguished row to its previous position and deletions compact the list. -/
def advanceWith (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A)
    (f : Policy d) (B : Board l A) {Aux : Board l A → Type*} (driver : Driver U B Aux) :
    Turn hl U hA f B Aux := by
  rcases B with ⟨p, S, N, hc, hs⟩
  cases priority (fun i => |err (S.r i) (S.s i)|) (score l (slackRows N S.r)) with
  | correct i high top _ =>
    cases p with
    | zero => exact Fin.elim0 i
    | succ p =>
      have htop : ∀ j, |err ((rest S i).r j) ((rest S i).s j)| ≤ |err (S.r i) (S.s i)| :=
        fun j => top (i.succAbove j)
      have step := correction_step hl hU hA _ _ _ _ _ _ _ _ _ (expose_center S N i hc) high htop
      refine finish hl hA driver step (expose i).symm false hs (Nat.le_succ _) ?_ ?_ ?_
      · rw [← expose_rows]
        have hex : (corrected (rest S i) (S.ρ i) (S.r i) (S.s i) (S.shift i) (S.reference i)
            (S.slack i)).s = S.s ∘ expose i := congrArg State.s (expose_state S i).symm
        rw [hex]
        exact .same (expose i)
      · simp only [corrected, addRow, slack_attach]
        exact .correct i _
      intro v δ b n prior _
      have ex := expose_extra S N i prior.extra
      exact ⟨⟨ex.margin, ex.fixed⟩, fun ht =>
        Run.correct (expose_run S N i prior.run) high htop ht⟩
  | delete i small ok _ =>
    cases p with
    | zero => exact Fin.elim0 i
    | succ p =>
      have he : ∀ j, -h₀ ≤ err ((rest S i).r j) ((rest S i).s j) :=
        fun j => (abs_le.mp (ok (i.succAbove j)).le).1
      have hi := (abs_le.mp (ok i).le).2
      have hq := (expose_score S N i l).trans_le small
      have step := deletion_step hl hU hA _ _ _ _ _ _ _ _ _ (expose_center S N i hc) he hi hq
      have hspace : (p : ℝ) * β ≤ Fintype.card d + β :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ p))
          (show 0 ≤ β by norm_num [β,w,c])).trans hs
      refine finish hl hA driver step (Equiv.refl (Fin p)) false hspace
        ((Nat.le_succ _).trans (Nat.le_succ _)) (.drop i) (.drop i) ?_
      intro v δ b n prior _
      exact ⟨⟨fun j => prior.extra.margin (i.succAbove j), prior.extra.fixed⟩, fun ht =>
        Run.delete (expose_run S N i prior.run) he hi hq ht⟩
  | problem ok large =>
    cases h : f S.X S.h with
    | done => exact .done h
    | lower =>
      refine finish hl hA driver (cap_step hl hU hA S N hc) (Equiv.refl (Fin p))
        true hs (Nat.le_succ _) (.same (Equiv.refl _)) (.same (Equiv.refl _)) ?_
      intro v δ b n prior hag
      have hb : b = none := by
        have ha : Agrees v δ b S.X (f S.X S.h) := hag rfl
        rw [h] at ha
        exact ha
      exact ⟨⟨prior.extra.margin, fun t ht => by simp [hb] at ht⟩, fun ht => prior.run.lower ht⟩
    | insert a ha =>
      have he := fun j => (ok j).le
      have hspace : ((p+1 : ℕ) : ℝ) * β ≤ Fintype.card d + β := by
        rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add_right (room hl _ large) _
      refine finish hl hA driver (insertion_step hl hU hA S N ha hc he)
        (expose (Fin.last p)).symm true hspace le_rfl (.append a _) ?_ ?_
      · simp only [inserted, addRow, slack_attach]
        exact .append _
      intro v δ b n prior hag
      have agree : Agrees v δ b S.X (f S.X S.h) := hag rfl
      rw [h] at agree
      have ha' : 0 ≤ a ⬝ᵥ (v-S.X) ∧ δ a ≤ a ⬝ᵥ (v-S.X) := agree
      refine ⟨⟨?_, prior.extra.fixed⟩, fun ht => prior.run.insert ha he ha'.1 ht⟩
      intro j
      cases j with
      | inl j => exact prior.extra.margin j
      | inr _ => exact add_le_add_left ha'.2 _

def advance (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A) (solver : Solver d)
    (f : Policy d) (B : Board l A) : Turn hl U hA f B (fun _ => Unit) :=
  advanceWith hl hU hA f B (simple hl solver U B)

end Feasibility.Edits.Controller
