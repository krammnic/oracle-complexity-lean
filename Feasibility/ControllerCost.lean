import Feasibility.ControllerOnline
import Feasibility.CostTape

/-!
# Quadratic work of the scheduled controller

The arithmetic model charges square block operations at the prescribed
rate. The cost includes both inverse updates, all reference scores,
the inner recurrence, and the scalar and vector allowance. The policy
is an oracle, whose internal cost is excluded.
-/
noncomputable section
namespace Feasibility.Edits.Controller
open Matrix Determinant Progress Endpoint Center
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι]
    {l : d → ℝ} {U A c : ℝ} {J n : ℕ} {B C : Board l A} {W : Tape d}

def levels (hd : 0 < Fintype.card d) : ℕ :=
  Nat.find (Schedule.Trace.level_exists (show 1 ≤ (Fintype.card d : ℝ) by exact_mod_cast hd))

omit [DecidableEq d] in
theorem levels_spec (hd : 0 < Fintype.card d) :
    Real.sqrt (Fintype.card d) ≤ (2:ℝ)^(levels hd) ∧
      (2:ℝ)^(levels hd) < 2 * Real.sqrt (Fintype.card d) :=
  Nat.find_spec (Schedule.Trace.level_exists (show 1 ≤ (Fintype.card d : ℝ) by exact_mod_cast hd))

/-- Execute the request with the inverse and scores produced by the
edit-specific reference operation. -/
def compute (W : Tape d) (hd : 0 < Fintype.card d) (J t : ℕ) (c : ℝ) (C : Board l A)
    (S : State d ι) (N : Matrix ι d ℝ)
    (R : RefEdit (slackRows C.N C.S.r) (slackRows N S.r)) :
    Schedule.Block.Charged (d → ℝ) :=
  let n : ℝ := Fintype.card d
  let K := Tape.rowFactor
  let F := R.apply c (Bank.data l (slackRows C.N C.S.r))
  let X := W.H.recenter W.V hd J t S l N A c F.value.scores
  ⟨X.value, W.H.slot J t (30 * Schedule.coeff c K) n + F.work +
    Arithmetic.overhead n (Fintype.card ι) + X.work⟩

/-- Every edit has a charged computation returning the actual displacement
and the next reference table, including restoration of the row order. -/
inductive Paid (U : ℝ) (J : ℕ) (B : Board l A) (W : Tape d)
    (hd : 0 < Fintype.card d) (c : ℝ) : ℕ → Board l A → Prop
  | initial : Paid U J B W hd c 0 B
  | next {n : ℕ} {C : Board l A} {ι : Type} [Fintype ι] {S T : State d ι}
      {N : Matrix ι d ℝ} {p : ℕ} (prior : Paid U J B W hd c n C)
      (e : Fin p ≃ ι) (change : Change C.N C.S.s N S.s)
      (R : RefEdit (slackRows C.N C.S.r) (slackRows N S.r))
      (result : Result S l N U A (W.model J (n+1) l S.z (capK A S.h)) T)
      (table : Bank.permute e (R.apply c (Bank.data l (slackRows C.N C.S.r))).value =
        Bank.data l (slackRows (reRows e N) (reState e T).r))
      (point : T.X = S.X + (compute W hd J (n+1) c C S N R).value)
      (charge : (compute W hd J (n+1) c C S N R).work ≤
        Tape.allowance c * (Fintype.card d : ℝ)^2)
      (hc : (reState e T).Centered l (reRows e N) A)
      (space : (p : ℝ) * β ≤ Fintype.card d + β) :
      Paid U J B W hd c (n+1) ⟨p, reState e T, reRows e N, hc, space⟩

theorem Scheduled.paid (hs : Scheduled U J B W n C)
    (hd : 0 < Fintype.card d) (hlo : Real.sqrt (Fintype.card d) ≤ (2:ℝ)^J)
    (hhi : (2:ℝ)^J < 2 * Real.sqrt (Fintype.card d))
    (hl : ∀ j, 0 < l j) (hA : 0 ≤ A) (hc : 0 ≤ c) :
    Paid U J B W hd c n C := by
  haveI : Nonempty d := Fintype.card_pos_iff.mp hd
  induction hs with
  | initial => exact .initial
  | @next n C ι _ S T N p prior e ch ref fit result center space ih =>
    obtain ⟨a, hN, hu⟩ := fit
    obtain ⟨_, hv, hw⟩ := (W.costed hd J hlo hhi l hl hc).2.2 (n+1) S N A a hN hu hA
    obtain ⟨htable, hcost⟩ := ref.cost hl hd hc Tape.factor_nonneg C.active
    refine .next ih e ch ref result ?_ ?_ ?_ center space
    · rw [htable, Bank.permute_value]
      simp only [reState, result.reference]
      rfl
    · rw [result.position]
      simp only [compute, htable]
      exact congrArg (S.X + ·) hv.symm
    · simp only [compute, htable]
      refine le_trans ?_ hw
      exact add_le_add (add_le_add (add_le_add le_rfl hcost) le_rfl) le_rfl

/-- Pointwise job deadlines and iteration bounds with a single depth
chosen from the dimension before any problem query. -/
structure Budget (U : ℝ) (B : Board l A) (W : Tape d) (hd : 0 < Fintype.card d)
    (c : ℝ) (n : ℕ) (C : Board l A) : Prop where
  edits : Paid U (levels hd) B W hd c n C
  batches : ∀ j < levels hd, ∀ t,
    (W.H.record (diagonal l) W.V c hd (levels hd-j) j t).work ≤
      (2:ℝ)^j * Schedule.quota j (Schedule.batch (30 * Schedule.coeff c Tape.rowFactor)
        (Fintype.card d) (W.H.job (levels hd-(j+1)) j t) j)
  rebuilds : ∀ t, (W.H.record (diagonal l) W.V c hd 0 (levels hd) t).work ≤
    (2:ℝ)^(levels hd) * Schedule.quota (levels hd)
      (Schedule.rebuild (30 * Schedule.coeff c Tape.rowFactor) (Fintype.card d))
  terminal : Arithmetic.overhead (Fintype.card d) C.p ≤
    (50 + 20*Tape.rowFactor) * (Fintype.card d : ℝ)^2

theorem Memory.budget (hd : 0 < Fintype.card d) (m : Memory U (levels hd) B n C)
    (hl : ∀ j, 0 < l j) (hA : 0 ≤ A) (hc : 0 ≤ c) :
    Budget U B m.tape hd c n C := by
  haveI : Nonempty d := Fintype.card_pos_iff.mp hd
  obtain ⟨hlo,hhi⟩ := levels_spec hd
  have hw := m.tape.costed hd _ hlo hhi l hl hc
  exact ⟨m.history.paid hd hlo hhi hl hA hc, hw.1, hw.2.1,
    (Arithmetic.scalar_bounds (by exact_mod_cast hd) Tape.factor_nonneg C.active).1⟩

/-- The complete finite controller, with no externally supplied history,
model selector, iteration gains, drift or active-set hypotheses. -/
theorem execute_work (hd : 0 < Fintype.card d) (hl : ∀ j, 0 < l j)
    (hU : 0 < U) (hA : 0 ≤ A) (hc : 0 ≤ c) (f : Policy d)
    (B : Board l A) (h : B.p = 0) (fuel : ℕ) :
    let P := execute hl hU hA (levels hd) f B h fuel
    P.calls ≤ fuel ∧ P.edits ≤ fuel ∧ (P.edits < fuel → f P.C.S.X P.C.S.h = .done) ∧
    Budget U B P.save.tape hd c P.edits P.C := by
  let P := execute hl hU hA (levels hd) f B h fuel
  exact ⟨P.budget, P.spent, P.stop, P.save.budget hd hl hA hc⟩

end Feasibility.Edits.Controller
