import Feasibility.ControllerTrace
import Feasibility.CostIteration

/-! # The quadratic slot bound for the controller's own request tape -/

noncomputable section
namespace Feasibility.Edits.Controller.Tape
open Matrix Determinant Progress Endpoint Center Schedule
open scoped Matrix

variable {d : Type*} [Fintype d] (T : Tape d) (hd : 0 < Fintype.card d)

/-- The controller's row count bound as a dimension-independent multiple. -/
def rowFactor := 1 + 1/β

theorem factor_nonneg : 0 ≤ rowFactor := by
  have hb : 0 < β := by norm_num [β,w,Progress.c]
  unfold rowFactor
  positivity

include hd in
theorem row_bound (t : ℕ) : ((T.H.active t).card : ℝ) ≤ rowFactor * Fintype.card d := by
  have hb : 0 < β := by norm_num [β,w,Progress.c]
  have hn : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ hb
  refine (T.space t).trans ?_
  calc
    _ ≤ (Fintype.card d : ℝ) + Fintype.card d * β :=
      add_le_add le_rfl (le_mul_of_one_le_left hb.le hn)
    _ = _ := by unfold rowFactor; field_simp; ring

def allowance (c : ℝ) := Trace.iterationConstant c rowFactor 1

theorem allowance_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ allowance c := by
  have hK := factor_nonneg
  have hsum : 0 ≤ ∑' j, term j := tsum_nonneg term_nonneg
  unfold allowance Trace.iterationConstant constant mult Schedule.coeff Bank.budget
  positivity

variable [DecidableEq d]

def displacement (J t : ℕ) (l : d → ℝ) (A c : ℝ) {ι : Type} [Fintype ι]
    (S : State d ι) (N : Matrix ι d ℝ) :=
  T.H.recenter T.V hd J t S l N A c (Bank.data l (slackRows N S.r)).scores

def work (J t : ℕ) (l : d → ℝ) (A c : ℝ) {ι : Type} [Fintype ι]
    (S : State d ι) (N : Matrix ι d ℝ) : ℝ :=
  let n : ℝ := Fintype.card d
  T.H.slot J t (30 * Schedule.coeff c rowFactor) n + 2 * Bank.budget c rowFactor * n^2 +
    Arithmetic.overhead n (Fintype.card ι) + (T.displacement hd J t l A c S N).work

/-- The chosen depth depends on dimension alone. Every job is paid for,
and every logged request receives its actual model, displacement and
pointwise arithmetic bound, with no drift or row bound as extra input. -/
theorem costed (J : ℕ) (hlo : Real.sqrt (Fintype.card d) ≤ (2:ℝ)^J)
    (hhi : (2:ℝ)^J < 2 * Real.sqrt (Fintype.card d))
    (l : d → ℝ) (hl : ∀ j, 0 < l j) {c : ℝ} (hc : 0 ≤ c) :
    let n : ℝ := Fintype.card d
    let C := 30 * Schedule.coeff c rowFactor
    (∀ j < J, ∀ t, (T.H.record (diagonal l) T.V c hd (J-j) j t).work ≤
      (2:ℝ)^j * quota j (batch C n (T.H.job (J-(j+1)) j t) j)) ∧
    (∀ t, (T.H.record (diagonal l) T.V c hd 0 J t).work ≤
      (2:ℝ)^J * quota J (rebuild C n)) ∧
    (∀ t {ι : Type} [Fintype ι] (S : State d ι) (N : Matrix ι d ℝ) (A : ℝ)
      (e : ι ≃ ↥(T.H.active t)), (∀ i, N i = T.V (e i).val) →
      (∀ i, T.H.u t (e i).val = -2 * Real.log (S.s i)) →
      0 ≤ A →
      Model (base S l N A) (T.model J t l S.z (capK A S.h)) ∧
      (T.displacement hd J t l A c S N).value =
        iter S l N A (T.model J t l S.z (capK A S.h)) steps ∧
      T.work hd J t l A c S N ≤ allowance c * n^2) :=
  T.H.iteration_schedule T.V hd J hlo hhi l hl hc factor_nonneg (T.row_bound hd)

omit [DecidableEq d] in
/-- The augmented dimension in the paper can include one extra coordinate. -/
theorem original_dimension {c n : ℝ} (hc : 0 ≤ c) (hn : 1 ≤ n)
    (hn' : (Fintype.card d : ℝ) ≤ n + 1) :
    allowance c * (Fintype.card d : ℝ)^2 ≤ 4 * allowance c * n^2 := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card d))
    (hn'.trans (by linarith : n+1 ≤ 2*n)) 2
  linarith only [mul_le_mul_of_nonneg_left h (allowance_nonneg hc)]

end Feasibility.Edits.Controller.Tape
