import Feasibility.RandomInfo

/-!
Adaptive progress in the concentrated-tape argument. Success indicators can
depend on the past, with no independence assumption. Conditioning only on
the number of previous successes suffices.
-/

open MeasureTheory Real Finset
open scoped Classical
noncomputable section
namespace Feasibility.RandomInfo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def count (A : ℕ → Set Ω) : ℕ → Ω → ℕ
  | 0, _ => 0
  | n+1, x => if x ∈ A n then count A n x + 1 else count A n x

variable {A : ℕ → Set Ω}

omit [MeasurableSpace Ω] in
theorem count_le (n : ℕ) (x : Ω) : count A n x ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count]; split <;> omega

theorem count_meas (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) : Measurable (count A n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite (hA n) (ih.add_const (1 : ℕ)) ih

private def w (j : ℕ) := exp (-log 2 * j)

private theorem sums (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) {S : Set Ω}
    (hS : MeasurableSet S) :
    Integrable (S.indicator (fun x => w (count A n x))) μ ∧
    (∫ x, S.indicator (fun x => w (count A n x)) x ∂μ) =
      ∑ j ∈ range (n+1), μ.real ({x | count A n x = j} ∩ S) * w j := by
  let T (j : ℕ) := {x | count A n x = j} ∩ S
  have hm (j : ℕ) : MeasurableSet (T j) :=
    ((count_meas hA n) (measurableSet_singleton j)).inter hS
  have hi (j : ℕ) (_ : j ∈ range (n+1)) :
      Integrable ((T j).indicator (fun _ => w j)) μ :=
    (integrable_const _).indicator (hm j)
  have he : S.indicator (fun x => w (count A n x)) =
      fun x => ∑ j ∈ range (n+1), (T j).indicator (fun _ => w j) x := by
    funext x
    by_cases h : x ∈ S
    · simp [Set.indicator, T, h, sum_ite_eq, Nat.lt_succ_of_le (count_le (A:=A) n x)]
    · simp [Set.indicator, T, h]
  rw [he]
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi]
  apply sum_congr rfl
  intro j _
  exact integral_indicator_const (w j) (hm j)

/-- Lower tail from progress probabilities on each count event. Zero-mass
conditioning events require no special cases. -/
theorem progress {J : ℕ} {p : ℝ} (hA : ∀ i, MeasurableSet (A i))
    (h : ∀ n < J, ∀ j ≤ n, p * μ.real {x | count A n x = j} ≤
      μ.real ({x | count A n x = j} ∩ A n)) :
    μ.real {x | (count A J x : ℝ) < p*J/2} ≤ exp (-(1-log 2)*p*J/2) := by
  let W (n : ℕ) (x : Ω) := w (count A n x)
  have hall (n : ℕ) : Integrable (W n) μ ∧
      (∫ x, W n x ∂μ) = ∑ j ∈ range (n+1), μ.real {x | count A n x = j} * w j := by
    simpa [W] using (sums (μ:=μ) hA n MeasurableSet.univ)
  have hstep (n : ℕ) (hn : n < J) :
      p * (∫ x, W n x ∂μ) ≤ ∫ x, (A n).indicator (W n) x ∂μ := by
    rw [(hall n).2, (sums hA n (hA n)).2, Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h n hn j (Nat.le_of_lt_succ (mem_range.mp hj)))
      (exp_pos _).le
  have hw (n : ℕ) : W (n+1) = fun x => W n x - 1/2 * (A n).indicator (W n) x := by
    funext x
    by_cases hx : x ∈ A n
    · simp only [W, count, if_pos hx, Set.indicator_of_mem hx, w, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, exp_add, exp_neg, exp_log (by norm_num : (0:ℝ) < 2)]
      ring
    · simp [W, count, hx]
  have hb (n : ℕ) (hn : n ≤ J) : (∫ x, W n x ∂μ) ≤ exp (n * (-p/2)) := by
    induction n with
    | zero => simp [W, count, w, measureReal_def]
    | succ n ih =>
      have hi := (hall n).1
      have h' := hstep n hn
      have hp := mul_le_mul_of_nonneg_right (add_one_le_exp (-p/2))
        (integral_nonneg (μ:=μ) (f:=W n) (fun _ => (exp_pos _).le))
      have hh := mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos (-p/2)).le
      rw [hw, integral_sub hi ((hi.indicator (hA n)).const_mul _),
        integral_const_mul, Nat.cast_succ, add_mul, one_mul, exp_add]
      linarith
  let S := {x | (count A J x : ℝ) < p*J/2}
  let c := exp (-log 2 * (p*J/2))
  have hs : MeasurableSet S :=
    (count_meas hA J) (Set.to_countable {j : ℕ | (j : ℝ) < p*J/2}).measurableSet
  have hle : ∀ x, S.indicator (fun _ => c) x ≤ W J x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (le_of_lt (show (count A J x : ℝ) < p*J/2 from hx))
        (neg_nonpos.mpr (log_pos (by norm_num : (1:ℝ) < 2)).le))
    · rw [Set.indicator_of_not_mem hx]
      exact (exp_pos _).le
  have ht := (integral_mono ((integrable_const c).indicator hs) (hall J).1 hle).trans (hb J le_rfl)
  rw [integral_indicator_const c hs, smul_eq_mul] at ht
  refine le_of_mul_le_mul_right ?_ (show 0 < c from exp_pos _)
  refine ht.trans_eq ?_
  unfold c
  rw [← exp_add]
  congr 1
  ring

end Feasibility.RandomInfo
