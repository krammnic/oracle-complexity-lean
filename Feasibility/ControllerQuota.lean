import Feasibility.ControllerWeights

/-!
# Computing the integer quotas by comparisons and arithmetic

We search from zero, so the number of failed tests is exactly the
computed quota. Even paying for the search again in each occupied
slot gives only a constant-factor increase in the total slot bound.
-/
noncomputable section
namespace Feasibility.Schedule
open Finset

namespace Search

variable {P : ℕ → Prop} [DecidablePred P]

/-- The least-index proof is erased. Each recursive call increments the
same counter and executes one further predicate test. -/
def first (P : ℕ → Prop) [DecidablePred P] (h : ∃ k, P k) (i : ℕ)
    (hi : i ≤ Nat.find h) : ℕ :=
  if hpi : P i then i else first P h (i+1)
    (Nat.lt_of_le_of_ne hi (by intro e; exact hpi (e.symm ▸ Nat.find_spec h)))
termination_by Nat.find h - i
decreasing_by
  have : i < Nat.find h := Nat.lt_of_le_of_ne hi (by
    intro e; exact hpi (e.symm ▸ Nat.find_spec h))
  omega

theorem first_spec (h : ∃ k, P k) (i : ℕ) (hi : i ≤ Nat.find h) :
    first P h i hi = Nat.find h := by
  rw [first]
  split
  · rename_i hp
    exact le_antisymm hi (Nat.find_min' h hp)
  · exact first_spec _ _ _
termination_by Nat.find h - i
decreasing_by
  rename_i hn
  have : i < Nat.find h := Nat.lt_of_le_of_ne hi (by
    intro e; exact hn (e.symm ▸ Nat.find_spec h))
  omega

theorem exact_quota {j : ℕ} {W : ℝ} (h : ∃ k, P k)
    (test : ∀ k : ℕ, quota j W ≤ (k : ℝ) ↔ P k) :
    (first P h 0 (Nat.zero_le _) : ℝ) = quota j W := by
  rw [first_spec]
  refine le_antisymm ?_ ((test _).mpr (Nat.find_spec h))
  have hq := Nat.find_min' h ((test ⌈W / (2:ℝ)^j⌉₊).mp le_rfl)
  exact Nat.cast_le.mpr hq

/-- The period and rank are already held by the corresponding job. -/
def batchOK (c d : ℝ) (r j k : ℕ) : Prop :=
  0 ≤ k*(2:ℝ)^j - c*d^2 ∧
    (c*d^2)^5 * (r:ℝ)^2 ≤ (k*(2:ℝ)^j - c*d^2)^5

def topOK (c d : ℝ) (j k : ℕ) : Prop :=
  (c*d^2)^5 * d^2 ≤ (k*(2:ℝ)^j)^5

instance (c d : ℝ) (r j k : ℕ) : Decidable (batchOK c d r j k) := by
  unfold batchOK; infer_instance

instance (c d : ℝ) (j k : ℕ) : Decidable (topOK c d j k) := by
  unfold topOK; infer_instance

variable {c d : ℝ}

theorem batch_exists (hc : 0 ≤ c) (d : ℝ) (b : Job) (j : ℕ) :
    ∃ k, batchOK c d (b.rank j) j k :=
  ⟨⌈batch c d b j / (2:ℝ)^j⌉₊, (batch_test hc b j _).mp le_rfl⟩

theorem top_exists (hc : 0 ≤ c) (hd : 0 ≤ d) (J : ℕ) : ∃ k, topOK c d J k :=
  ⟨⌈rebuild c d / (2:ℝ)^J⌉₊, (rebuild_test hc hd J _).mp le_rfl⟩

def batchCount (hc : 0 ≤ c) (d : ℝ) (b : Job) (j : ℕ) :=
  first _ (batch_exists hc d b j) 0 (Nat.zero_le _)

def topCount (hc : 0 ≤ c) (hd : 0 ≤ d) (J : ℕ) :=
  first _ (top_exists hc hd J) 0 (Nat.zero_le _)

theorem batchCount_eq (hc : 0 ≤ c) (d : ℝ) (b : Job) (j : ℕ) :
    (batchCount hc d b j : ℝ) = quota j (batch c d b j) :=
  exact_quota _ (batch_test hc b j)

theorem topCount_eq (hc : 0 ≤ c) (hd : 0 ≤ d) (J : ℕ) :
    (topCount hc hd J : ℝ) = quota J (rebuild c d) :=
  exact_quota _ (rebuild_test hc hd J)

/-- Construct a quota using only the row difference and arithmetic
comparisons between current and parent weights. -/
def rawBatch {D : ℝ} (T : Trace D) (w : ℕ → ℕ → ℝ)
    (hw : ∀ t i, i ∈ T.active t → w t i = Real.exp (T.u t i))
    (hc : 0 ≤ c) (d : ℝ) (r j t : ℕ) :=
  first (batchOK c d (T.rawRank w r j t) j) (by
    rw [T.rawRank_eq hw]
    exact batch_exists hc d _ _) 0 (Nat.zero_le _)

theorem rawBatch_eq {D : ℝ} (T : Trace D) (w : ℕ → ℕ → ℝ)
    (hw : ∀ t i, i ∈ T.active t → w t i = Real.exp (T.u t i))
    (hc : 0 ≤ c) (d : ℝ) (r j t : ℕ) :
    (rawBatch T w hw hc d r j t : ℝ) = quota j (batch c d (T.job r j t) j) := by
  apply exact_quota
  intro k
  rw [T.rawRank_eq hw]
  exact batch_test hc _ _ _

/-- Twenty units cover evaluating the fixed degree-five expression,
both comparisons and incrementing the counter. Periods are shared.
We include one extra test at termination for every level. -/
def work (hc : 0 ≤ c) (hd : 0 ≤ d) (J : ℕ) (jobs : ℕ → Job) :=
  (∑ j ∈ range J, 20 * ((batchCount hc d (jobs j) j : ℝ) + 1)) +
    20 * ((topCount hc hd J : ℝ) + 1)

theorem work_le {D : ℝ} {J : ℕ} (hc : 0 ≤ c) (hd : 1 ≤ d)
    (hlo : Real.sqrt d ≤ (2:ℝ)^J) (hhi : (2:ℝ)^J < 2 * Real.sqrt d)
    (jobs : ℕ → Job) (valid : ∀ j ∈ range J, (jobs j).Valid j D) :
    work hc (zero_le_one.trans hd) J jobs ≤ 20 * (constant c D + 2) * d^2 := by
  have hu := slot_bound hc hd hlo hhi jobs valid
  have hn : (J:ℝ) + 1 ≤ 2*d^2 := by
    have h : (J:ℝ)+1 ≤ (2:ℝ)^J := by
      exact_mod_cast (show J + 1 ≤ (2:ℕ)^J from Nat.lt_two_pow_self)
    have hs : Real.sqrt d ≤ d := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hd
        (show (1:ℝ)/2 ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
    nlinarith
  have hp : 0 ≤ ((J:ℝ)+1) * (c*d) := by
    have : 0 ≤ d := by linarith
    positivity
  unfold work
  simp only [batchCount_eq, topCount_eq, ← mul_sum, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, mul_one]
  linarith only [hu,hn,hp]

end Search
end Feasibility.Schedule
