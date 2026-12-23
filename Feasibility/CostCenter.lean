import Feasibility.CostSchedule
import Feasibility.CenterEdit

/-!
# Connecting the scheduled inverse to recentering

The movement bound for a concrete recentering result implies the squared log
drift bound. Conversely the time-t scheduled matrix, with one cap column
added, is a valid model for the inner recurrence on the post-edit state.
An equivalence permits any ordering of the currently active identifiers.
-/

noncomputable section
namespace Feasibility
open Matrix Progress Determinant Endpoint Center
open scoped Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {S T : State d ι} {l : d → ℝ} {N : Matrix ι d ℝ} {U A : ℝ} {M : Matrix d d ℝ}

namespace Edits.Controller

theorem drift_sharp (hl : ∀ j, 0 < l j) (hA : 0 ≤ A) (ht : Result S l N U A M T) :
    ∑ i, (-2 * Real.log (T.s i) - -2 * Real.log (S.s i))^2 ≤ (3/1000:ℝ)^2 := by
  let v := T.X - S.X
  have hv : v ⬝ᵥ base S l N A *ᵥ v < (1/1000:ℝ)^2 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/1000)).mp ht.distance
  rw [base, metric_raw l S.z N S.s v hA S.hpos] at hv
  have hr : 0 ≤ ridgeSq l v :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hl j).le (sq_nonneg _)
  have hk := mul_nonneg (capK_nonneg S.hpos hA) (sq_nonneg (S.z ⬝ᵥ v))
  have hs (i : ι) : T.s i = S.s i + (N *ᵥ v) i := by
    simpa only [State.slackAt, sub_self, mulVec_zero, Pi.zero_apply, add_zero, v] using
      congrFun (ht.slackAt T.X) i
  have hsmall : ∑ i, (T.s i / S.s i - 1)^2 ≤ (1/1000:ℝ)^2 := by
    calc
      _ = ∑ i, 1/(S.s i)^2 * ((N *ᵥ v) i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hs i]
        field_simp [(S.slack i).ne']
      _ ≤ _ := by linarith only [hr,hk,hv]
  have hd := (Woodbury.persistent_drift S.slack hsmall).2
  simpa only [Real.log_inv, Real.log_pow, Nat.cast_ofNat, neg_mul] using hd

theorem drift (hl : ∀ j, 0 < l j) (hA : 0 ≤ A) (ht : Result S l N U A M T) :
    ∑ i, (-2 * Real.log (T.s i) - -2 * Real.log (S.s i))^2 ≤ (1:ℝ)^2 :=
  (drift_sharp hl hA ht).trans (by norm_num)

end Edits.Controller

namespace Schedule.Trace

variable {D : ℝ} (H : Trace D) (B : ℕ → d → ℝ) (J t : ℕ)

/-- The changing cap is an extra column, never part of the persistent row history. -/
def capColumn (z : d → ℝ) (k : ℝ) : Matrix d Unit ℝ :=
  Matrix.of fun i _ => Real.sqrt k * z i

def capped (l z : d → ℝ) (k : ℝ) :=
  H.snapshot (diagonal l) B J 0 t + capColumn z k * (capColumn z k)ᵀ

omit [Fintype d] in
theorem capped_symm (l z : d → ℝ) (k : ℝ) : (H.capped B J t l z k).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, capped, transpose_add,
    transpose_mul, transpose_transpose]
  congr 1
  rw [snapshot, gram, Woodbury.weightedGram, transpose_add, diagonal_transpose,
    transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]

theorem capped_form (l z : d → ℝ) {k : ℝ} (hk : 0 ≤ k) (x : d → ℝ) :
    x ⬝ᵥ H.capped B J t l z k *ᵥ x =
      x ⬝ᵥ H.snapshot (diagonal l) B J 0 t *ᵥ x + k * (z ⬝ᵥ x)^2 := by
  have he : ((capColumn z k)ᵀ *ᵥ x) () = Real.sqrt k * (z ⬝ᵥ x) := by
    simp only [capColumn, mulVec, transpose_apply, of_apply, dotProduct, Finset.mul_sum,
      mul_assoc]
  rw [capped, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec x (capColumn z k),
    ← mulVec_transpose]
  congr 1
  rw [dotProduct, Fintype.sum_unique, show (default : Unit) = () by rfl, he, ← sq, mul_pow,
    Real.sq_sqrt hk]

omit [Fintype d] [DecidableEq d] in
theorem exp_log_weight {s : ℝ} (hs : 0 < s) : Real.exp (-2 * Real.log s) = 1 / s^2 := by
  rw [neg_mul, Real.exp_neg, one_div]
  congr 1
  rw [← Real.exp_log (pow_pos hs 2), Real.log_pow]
  norm_num

theorem metric_gram (e : ι ≃ ↥(H.active t)) (hN : ∀ i, N i = B (e i).val)
    (hs : ∀ i, H.u t (e i).val = -2 * Real.log (S.s i))
    (l : d → ℝ) (hA : 0 ≤ A) (x : d → ℝ) :
    x ⬝ᵥ base S l N A *ᵥ x = x ⬝ᵥ gram (diagonal l) B (H.active t) (H.u t) *ᵥ x +
      capK A S.h * (S.z ⬝ᵥ x)^2 := by
  have hr : x ⬝ᵥ diagonal l *ᵥ x = ridgeSq l x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    ring
  rw [base, metric_raw l S.z N S.s x hA S.hpos, gram, Woodbury.weightedGram_form, hr,
    add_right_comm]
  congr 2
  apply Fintype.sum_equiv e
  intro i
  simp only [weights, hs, exp_log_weight (S.slack i), mulVec, rows, of_apply, hN]

/-- The matrix actually supplied to the fixed-length recentering loop. -/
theorem center_model (e : ι ≃ ↥(H.active t)) (hN : ∀ i, N i = B (e i).val)
    (hs : ∀ i, H.u t (e i).val = -2 * Real.log (S.s i))
    (hl : ∀ j, 0 < l j) (hA : 0 ≤ A) :
    Model (base S l N A) (H.capped B J t l S.z (capK A S.h)) := by
  have hk := capK_nonneg S.hpos hA
  have h (x : d → ℝ) := H.snapshot_bound B (Woodbury.diagonal_positive hl) J t x
  refine ⟨H.capped_symm B J t _ _ _, ?_, ?_⟩
  · intro x
    rw [H.metric_gram B t e hN hs l hA, H.capped_form B J t _ _ hk]
    linarith only [(h x).1, mul_nonneg hk (sq_nonneg (S.z ⬝ᵥ x))]
  · intro x
    rw [H.metric_gram B t e hN hs l hA, H.capped_form B J t _ _ hk]
    linarith only [(h x).2, mul_nonneg hk (sq_nonneg (S.z ⬝ᵥ x))]

/-- Use the stored inverse and one rank-one batch. The entrywise charge
includes scaling the new column and adding the dense correction. -/
def capSolve (l z : d → ℝ) (k c : ℝ) (hd : 0 < Fintype.card d) :
    Block.Charged (Matrix d d ℝ) :=
  let X := Block.update c false (H.record (diagonal l) B c hd J 0 t).value (capColumn z k)
  ⟨X.value, X.work + entryCost c (Fintype.card d) 0 1⟩

theorem capSolve_value (hl : ∀ j, 0 < l j) (z : d → ℝ) (k c : ℝ)
    (hd : 0 < Fintype.card d) :
    (H.capSolve B J t l z k c hd).value = (H.capped B J t l z k)⁻¹ := by
  have h := Woodbury.diagonal_positive hl
  simp only [capSolve, Block.update_value, Bool.false_eq_true, if_false, H.record_value B c hd h]
  rw [capped, Woodbury.insert_batch (show Woodbury.Positive (H.snapshot (diagonal l) B J 0 t)
    from gram_pos B h _ _)]
  rfl

theorem capSolve_work (l z : d → ℝ) (k : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : 0 < Fintype.card d) :
    (H.capSolve B J t l z k c hd).work ≤ 40*c * (Fintype.card d : ℝ)^2 := by
  let X := (H.record (diagonal l) B c hd J 0 t).value
  have h1 : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
  have h := Block.update_bound hc (show 2*c ≤ 2*c by rfl) false X (capColumn z k)
    (by simpa using hd)
  simp only [Fintype.card_unit, Nat.cast_one] at h
  have h' := updateCost_le (show 0 ≤ 2*c by positivity) (Nat.cast_nonneg (Fintype.card d))
    (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ 1 by rfl)
  rw [Real.one_rpow, mul_one] at h'
  have he := entryCost_le hc (show (0:ℝ) ≤ 0 by norm_num) h1 le_rfl (by positivity)
    zero_le_one h1
  unfold coeff at he
  change (Block.update c false X (capColumn z k)).work + _ ≤ _
  linarith only [h,h',he]

end Schedule.Trace
end Feasibility
