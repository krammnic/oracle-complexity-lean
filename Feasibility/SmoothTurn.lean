import Feasibility.ControllerCost

/-!
# Smooth lifted controller

Every row has final coordinate one. The cap changes only on a queried
lowering reply, by exactly the decrement applied to the objective bound.
-/
noncomputable section
namespace Feasibility.Edits.Controller
open Matrix Determinant Progress Endpoint Center
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]
    {l : d ⊕ Unit → ℝ} {U A : ℝ}

structure Shape (H : ℝ) (B : Board l A) : Prop where
  row : ∀ i, B.N i (.inr ()) = 1
  cap : ∀ p, B.S.capAt p = H - p (.inr ())

variable (hl : ∀ j, 0 < l j) (U : ℝ) (hA : 0 ≤ A)

inductive SmoothTurn (f : Policy (d ⊕ Unit)) (H : ℝ) (B : Board l A)
    (Aux : Board l A → Type*) where
  | next (C : Board l A) (asks lowered : Bool) (link : Link U B C) (save : Aux C)
      (law : lowered = true ↔ asks = true ∧ f B.S.X B.S.h = .lower)
      (shape : Shape (if lowered then H - (B.S.h - nextCap A B.S.h) else H) C)
      (preserve : ∀ {v δ b n}, Valid hl U hA v δ b n B →
        (asks = true → Agrees v δ b B.S.X (f B.S.X B.S.h)) →
        Valid hl U hA v δ b (n+1) C)

variable {U} {hl hA} {ι κ : Type} [Fintype ι] [Fintype κ] {p : ℕ}

def smoothFinish (hl : ∀ j, 0 < l j) (hA : 0 ≤ A)
    {f : Policy (d ⊕ Unit)} {H : ℝ} {B : Board l A} {Aux : Board l A → Type*} (driver : Driver U B Aux)
    {O : State (d ⊕ Unit) κ} {F : Matrix κ (d ⊕ Unit) ℝ} {S : State (d ⊕ Unit) ι} {N : Matrix ι (d ⊕ Unit) ℝ}
    (step : Step O F S N l U A) (e : Fin p ≃ ι) (asks : Bool)
    (space : (p : ℝ) * β ≤ Fintype.card (d ⊕ Unit) + β) (size : p ≤ B.p + 1)
    (change : Change B.N B.S.s N S.s)
    (ref : RefEdit (slackRows B.N B.S.r) (slackRows N S.r))
    (lowered : Bool)
    (law : lowered = true ↔ asks = true ∧ f B.S.X B.S.h = .lower)
    (row : ∀ i, N i (.inr ()) = 1)
    (cap : ∀ v, S.capAt v = (if lowered then H - (B.S.h - nextCap A B.S.h) else H)
      - v (.inr ()))
    (carry : ∀ {v δ b n}, Valid hl U hA v δ b n B →
      (asks = true → Agrees v δ b B.S.X (f B.S.X B.S.h)) →
      Extra v δ b S N ∧ ∀ {M T}, Trajectory S N l A M T → Run hl U hA v (n+1) T N) :
    SmoothTurn hl U hA f H B Aux := by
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
  refine .next ⟨p, reState e T, reRows e N, centered_reorder hr.centered e, space⟩ asks lowered
    (.edit e change hr _ _) (m.save e hr _ _) law
    ⟨fun i => row (e i), fun v => (hr.capAt v).trans (cap v)⟩ ?_
  intro v δ b n prior ok
  obtain ⟨extra, run⟩ := carry prior ok
  exact ⟨(run ht).reorder e, (extra.move ht).reorder e,
    size.trans (Nat.succ_le_succ prior.count)⟩


/-- The active list grows only on insertion. Corrections restore the
distinguished row to its previous position and deletions compact the list. -/
def smoothAdvance (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A)
    (f : Policy (d ⊕ Unit)) (H : ℝ) (B : Board l A) {Aux : Board l A → Type*} (driver : Driver U B Aux)
    (shape : Shape H B)
    (nonterminal : f B.S.X B.S.h ≠ .done)
    (row : ∀ a ha, f B.S.X B.S.h = .insert a ha → a (.inr ()) = 1) :
    SmoothTurn hl U hA f H B Aux := by
  rcases B with ⟨p, S, N, hc, hs⟩
  cases priority (fun i => |err (S.r i) (S.s i)|) (score l (slackRows N S.r)) with
  | correct i high top _ =>
    cases p with
    | zero => exact Fin.elim0 i
    | succ p =>
      have htop : ∀ j, |err ((rest S i).r j) ((rest S i).s j)| ≤ |err (S.r i) (S.s i)| :=
        fun j => top (i.succAbove j)
      have step := correction_step hl hU hA _ _ _ _ _ _ _ _ _ (expose_center S N i hc) high htop
      refine smoothFinish hl hA driver step (expose i).symm false hs (Nat.le_succ _) ?_ ?_ false (by simp) ?_ shape.cap ?_
      · rw [← expose_rows]
        have hex : (corrected (rest S i) (S.ρ i) (S.r i) (S.s i) (S.shift i) (S.reference i)
            (S.slack i)).s = S.s ∘ expose i := congrArg State.s (expose_state S i).symm
        rw [hex]
        exact .same (expose i)
      · simp only [corrected, addRow, slack_attach]
        exact .correct i _
      · rw [← expose_rows]
        exact fun j => shape.row (expose i j)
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
      have hspace : (p : ℝ) * β ≤ Fintype.card (d ⊕ Unit) + β :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ p))
          (show 0 ≤ β by norm_num [β,w,c])).trans hs
      refine smoothFinish hl hA driver step (Equiv.refl (Fin p)) false hspace
        ((Nat.le_succ _).trans (Nat.le_succ _)) (.drop i) (.drop i) false (by simp)
          (fun j => shape.row (i.succAbove j)) shape.cap ?_
      intro v δ b n prior _
      exact ⟨⟨fun j => prior.extra.margin (i.succAbove j), prior.extra.fixed⟩, fun ht =>
        Run.delete (expose_run S N i prior.run) he hi hq ht⟩
  | problem ok large =>
    cases h : f S.X S.h with
    | done => exact False.elim (nonterminal h)
    | lower =>
      refine smoothFinish hl hA driver (cap_step hl hU hA S N hc) (Equiv.refl (Fin p))
        true hs (Nat.le_succ _) (.same (Equiv.refl _)) (.same (Equiv.refl _)) true
        (by simp [h]) shape.row ?_ ?_
      · intro v
        have hold : S.h + S.z ⬝ᵥ (v - S.X) = H - v (.inr ()) := shape.cap v
        change nextCap A S.h + S.z ⬝ᵥ (v - S.X) = H - (S.h - nextCap A S.h) - v (.inr ())
        linarith only [hold]
      intro v δ b n prior hag
      have hb : b = none := by
        have ha : Agrees v δ b S.X (f S.X S.h) := hag rfl
        rw [h] at ha
        exact ha
      exact ⟨⟨prior.extra.margin, fun t ht => by simp [hb] at ht⟩, fun ht => prior.run.lower ht⟩
    | insert a ha =>
      have he := fun j => (ok j).le
      have hspace : ((p+1 : ℕ) : ℝ) * β ≤ Fintype.card (d ⊕ Unit) + β := by
        rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add_right (room hl _ large) _
      refine smoothFinish hl hA driver (insertion_step hl hU hA S N ha hc he)
        (expose (Fin.last p)).symm true hspace le_rfl (.append a _) ?_ false (by simp [h]) ?_ shape.cap ?_
      · simp only [inserted, addRow, slack_attach]
        exact .append _
      · rintro (j|_)
        · exact shape.row j
        · exact row a ha h
      intro v δ b n prior hag
      have agree : Agrees v δ b S.X (f S.X S.h) := hag rfl
      rw [h] at agree
      have ha' : 0 ≤ a ⬝ᵥ (v-S.X) ∧ δ a ≤ a ⬝ᵥ (v-S.X) := agree
      refine ⟨⟨?_, prior.extra.fixed⟩, fun ht => prior.run.insert ha he ha'.1 ht⟩
      intro j
      cases j with
      | inl j => exact prior.extra.margin j
      | inr _ => exact add_le_add_left ha'.2 _

end Feasibility.Edits.Controller
