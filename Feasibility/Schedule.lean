import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Worst-case dyadic work allocation for inverse maintenance

We use half-open time intervals. A job of period k starting at t owns
slots t, ..., t+k-1 and is available at the beginning of slot t+k.
The job of start time zero denotes the empty initial state.

The final bound in `Trace.scheduled_maintenance` uses square-block
multiplication and inversion costs as its arithmetic model. We prove
the drift, tolerance loss, row count, block tiling estimate, summation
over levels and rounding bounds for slot budgets. This file does not
implement matrix multiplication or a real RAM.
-/

noncomputable section
namespace Feasibility.Schedule
open Finset

/-- Most recent available job of period 2k at the beginning of slot t. -/
def parent (t k : ℕ) := 2*k * (t / (2*k) - 1)

theorem parent_spec (t k : ℕ) (hk : 0 < k) :
    2*k ∣ parent t k ∧
    (parent t k = 0 ∨ parent t k + 2*k ≤ t) ∧
    t < parent t k + 4*k := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  have hm := Nat.div_add_mod t (2*k)
  have hl := Nat.mod_lt t (show 0 < 2*k by omega)
  unfold parent
  cases h : t / (2*k) with
  | zero => rw [h, mul_zero] at hm; simp; omega
  | succ q => rw [h, Nat.mul_succ] at hm; rw [Nat.succ_sub_one]; omega

/-- Jobs of one period never compete in the same slot. -/
theorem disjoint_jobs {k i j : ℕ} (hi : k ∣ i) (hj : k ∣ j) (hlt : i < j) :
    i + k ≤ j := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, rfl⟩ := hj
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left k (Nat.succ_le_of_lt (lt_of_mul_lt_mul_left' hlt))

/-- The rounded-up budget pays for the job within its period. -/
theorem completes {W : ℝ} {k : ℕ} (hk : 0 < k) :
    W ≤ k * (⌈W / k⌉₊ : ℝ) := by
  rw [mul_comm, ← div_le_iff₀ (show 0 < (k : ℝ) by positivity)]
  exact Nat.le_ceil _

def factor (j : ℕ) : ℝ := 1 + 1 / (4 * (j + 1 : ℝ))
def gapDen (j : ℕ) : ℝ := 5 * (j + 1 : ℝ) * (j + 2 : ℝ)

/-- The child level strictly increases the permitted log error. -/
theorem gap (j : ℕ) :
    1 / gapDen j ≤ Real.log (factor j) - Real.log (factor (j+1)) := by
  have h : ∀ i, 0 < factor i := fun i => by unfold factor; positivity
  rw [← Real.log_div (h j).ne' (h (j+1)).ne']
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos (h j) (h (j+1))))
  rw [inv_div]
  unfold factor gapDen
  push_cast
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Discrete Cauchy-Schwarz for a sequence of log weights on a fixed
set of persistent identifiers. The time index is relative to the parent. -/
theorem drift (I : Finset ℕ) (u : ℕ → ℕ → ℝ) (N : ℕ) (D : ℝ)
    (h : ∀ t ∈ range N, ∑ i ∈ I, (u (t+1) i - u t i)^2 ≤ D^2) :
    ∑ i ∈ I, (u N i - u 0 i)^2 ≤ (N * D)^2 := by
  calc
    _ ≤ ∑ i ∈ I, (N : ℝ) * ∑ t ∈ range N, (u (t+1) i - u t i)^2 := by
      apply sum_le_sum
      intro i _
      have H := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ))
        (fun t => u (t+1) i - u t i)
      simpa only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
        sum_range_sub (fun t => u t i)] using H
    _ ≤ (N : ℝ) * ∑ _t ∈ range N, D^2 := by
      rw [← mul_sum, sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Information for a non-top-level job. The log weights exclude identifiers
that were inserted or deleted between the parent and the child. -/
structure Job where
  start : ℕ
  persistent : Finset ℕ
  logs : ℕ → ℕ → ℝ
  inherited : ℕ → ℝ
  edits : ℕ

namespace Job
variable (b : Job)

def age (j : ℕ) := b.start - parent b.start (2^j)

def changed (j : ℕ) :=
  b.persistent.filter fun i =>
    Real.log (factor j) < |b.logs (b.age j) i - b.inherited i|

def rank (j : ℕ) : ℕ := b.edits + 2 * (b.changed j).card

structure Valid (j : ℕ) (D : ℝ) : Prop where
  /-- At most one insertion/deletion per slot, aggregated over the interval. -/
  edits_le : b.edits ≤ b.age j
  accuracy : ∀ i ∈ b.persistent, |b.logs 0 i - b.inherited i| ≤ Real.log (factor (j+1))
  movement : ∀ t ∈ range (b.age j),
    ∑ i ∈ b.persistent, (b.logs (t+1) i - b.logs t i)^2 ≤ D^2

theorem age_le (j : ℕ) : (b.age j : ℝ) ≤ 4 * (2:ℝ)^j := by
  have h := (parent_spec b.start (2^j) (by positivity)).2.2
  have ha : b.age j ≤ 4 * 2^j := by unfold age; omega
  exact_mod_cast ha

theorem changed_le {j : ℕ} {D : ℝ} (h : b.Valid j D) :
    ((b.changed j).card : ℝ) ≤ (gapDen j * b.age j * D)^2 := by
  calc
    _ = ∑ _i ∈ b.changed j, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ b.changed j, (gapDen j)^2 * (b.logs (b.age j) i - b.logs 0 i)^2 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨his, htest⟩ := mem_filter.mp hi
      have hb : 1 / gapDen j ≤ |b.logs (b.age j) i - b.logs 0 i| := by
        linarith [gap j, h.accuracy i his,
          abs_sub_le (b.logs (b.age j) i) (b.logs 0 i) (b.inherited i)]
      have hp : 0 < gapDen j := by unfold gapDen; positivity
      have hm := (div_le_iff₀ hp).mp hb
      have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hm 2
      rwa [one_pow, mul_pow, sq_abs, mul_comm] at hs
    _ ≤ (gapDen j)^2 * ∑ i ∈ b.persistent, (b.logs (b.age j) i - b.logs 0 i)^2 := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (gapDen j)^2 * (b.age j * D)^2 :=
      mul_le_mul_of_nonneg_left (drift _ _ _ _ h.movement) (sq_nonneg _)
    _ = _ := by ring

/-- Counting a replacement twice, with a uniform explicit constant. -/
theorem rank_le {j : ℕ} {D : ℝ} (h : b.Valid j D) :
    (b.rank j : ℝ) ≤ (4 + 3200*D^2) * ((2:ℝ)^j)^2 * ((j:ℝ)+1)^4 := by
  have ha := b.age_le j
  have hg : gapDen j ≤ 10 * ((j:ℝ) + 1)^2 := by
    unfold gapDen
    nlinarith
  have h1 : (b.edits : ℝ) ≤ 4 * ((2:ℝ)^j)^2 * ((j:ℝ)+1)^4 := by
    have hu : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    have hv : 1 ≤ ((j:ℝ)+1)^4 := one_le_pow₀ (by simp)
    have he : (b.edits : ℝ) ≤ b.age j := by exact_mod_cast h.edits_le
    exact he.trans (ha.trans ((show 4*(2:ℝ)^j ≤ 4*((2:ℝ)^j)^2 by nlinarith).trans
      (le_mul_of_one_le_right (by positivity) hv)))
  have h2 : ((b.changed j).card : ℝ) ≤
      (10 * ((j:ℝ) + 1)^2)^2 * (4 * (2:ℝ)^j)^2 * D^2 := by
    refine (b.changed_le h).trans ?_
    rw [mul_pow, mul_pow]
    have hg0 : 0 ≤ gapDen j := by unfold gapDen; positivity
    gcongr
  unfold rank
  push_cast
  linarith only [h1,h2]
end Job

/-- Exponential decay after dividing the job cost by its period.
The polynomial factor below rounds exponent 8/5 up to 2. -/
def ratio : ℝ := (2:ℝ) ^ ((4:ℝ)/5 - 1)
def term (j : ℕ) : ℝ := ((j:ℝ)+1)^2 * ratio^j
def mult (D : ℝ) := 1 + (4 + 3200*D^2) ^ ((2:ℝ)/5)

theorem term_nonneg (j : ℕ) : 0 ≤ term j := by unfold term ratio; positivity

theorem term_summable : Summable term := by
  have hp : 0 < ratio := by unfold ratio; positivity
  have hr : ratio < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hn : ‖ratio‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hp]; exact hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (2:ℝ)
  have h0 := summable_geometric_of_lt_one hp.le hr
  refine ((h2.add h1).add h0).congr ?_
  intro n
  unfold term
  ring

theorem Job.discount {j : ℕ} {D : ℝ} {b : Job} (h : b.Valid j D) :
    (1 + (b.rank j : ℝ)^((2:ℝ)/5)) / (2:ℝ)^j ≤ mult D * term j := by
  let k := (2:ℝ)^j
  let z := (j:ℝ) + 1
  let A := 4 + 3200*D^2
  have hk : 1 ≤ k := one_le_pow₀ (by norm_num)
  have hz : 1 ≤ z := by unfold z; simp
  have hk0 : 0 < k := by linarith
  have hz0 : 0 < z := by linarith
  have ha0 : 0 < A := by unfold A; positivity
  have hpower : (b.rank j : ℝ)^((2:ℝ)/5) ≤
      A^((2:ℝ)/5) * k^((4:ℝ)/5) * z^2 := by
    refine (Real.rpow_le_rpow (by positivity) (b.rank_le h) (by norm_num : (0:ℝ) ≤ 2/5)).trans ?_
    change (A * k^2 * z^4)^((2:ℝ)/5) ≤ _
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ha0.le (by positivity),
      ← Real.rpow_natCast_mul hk0.le, ← Real.rpow_natCast_mul hz0.le]
    norm_num
    have hzz : z ^ ((8:ℝ)/5) ≤ z ^ (2:ℕ) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
    gcongr
  have h1 : 1 ≤ k^((4:ℝ)/5) * z^2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hk (by norm_num)) (one_le_pow₀ hz)
  have hratio : ratio^j = k ^ ((4:ℝ)/5) / k := by
    unfold ratio k
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num),
      Real.rpow_sub (by positivity), Real.rpow_one]
  unfold term mult
  rw [hratio]
  change (1 + (b.rank j : ℝ)^((2:ℝ)/5)) / k ≤
    (1 + A^((2:ℝ)/5)) * (z^2 * (k^((4:ℝ)/5) / k))
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hk0]
  linarith only [h1,hpower]

/-- The rounded-up budget in a single slot for a job of period 2^j. -/
def quota (j : ℕ) (W : ℝ) : ℝ := (⌈W / (2:ℝ)^j⌉₊ : ℝ)

theorem quota_covers (j : ℕ) (W : ℝ) : W ≤ (2:ℝ)^j * quota j W := by
  simpa only [quota, Nat.cast_pow, Nat.cast_ofNat] using
    (completes (W := W) (k := 2^j) (by positivity))

theorem quota_le {j : ℕ} {W : ℝ} (h : 0 ≤ W) : quota j W ≤ W/(2:ℝ)^j + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

/-- An admissible upper bound on the number of arithmetic operations
of a non-top-level job. The input bound already includes the cost of
preparing dense arrays and of the two rank-update batches. -/
def batch (c d : ℝ) (b : Job) (j : ℕ) :=
  c * d^2 * (1 + (b.rank j : ℝ)^((2:ℝ)/5))

/-- The top level always rebuilds from scratch. -/
def rebuild (c d : ℝ) := c * d^2 * d^((2:ℝ)/5)

theorem batch_quota {c d D : ℝ} {j : ℕ} {b : Job}
    (hc : 0 ≤ c) (h : b.Valid j D) :
    quota j (batch c d b j) ≤ c * d^2 * mult D * term j + 1 := by
  unfold batch
  refine (quota_le (by positivity)).trans ?_
  rw [mul_div_assoc, mul_assoc (c * d^2)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Job.discount h) (by positivity)) _

theorem rebuild_quota {c d : ℝ} {J : ℕ} (hc : 0 ≤ c) (hd : 1 ≤ d)
    (hJ : Real.sqrt d ≤ (2:ℝ)^J) :
    quota J (rebuild c d) ≤ c * d^2 + 1 := by
  have hd0 : 0 < d := by linarith
  unfold rebuild
  refine (quota_le (by positivity)).trans ?_
  have h : d^((2:ℝ)/5) ≤ (2:ℝ)^J := by
    rw [Real.sqrt_eq_rpow] at hJ
    exact (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)).trans hJ
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def constant (c D : ℝ) := c * mult D * (∑' j, term j) + 3*c + 2

/-- Worst-case bound for any family of concurrently active jobs.
We charge even idle levels their full quota and add c*d setup work per
level, even when all jobs start simultaneously. Only c and D enter the
constant, independent of dimension, time, number of levels or history. -/
theorem slot_bound {c d D : ℝ} {J : ℕ} (hc : 0 ≤ c) (hd : 1 ≤ d)
    (hlo : Real.sqrt d ≤ (2:ℝ)^J) (hhi : (2:ℝ)^J < 2 * Real.sqrt d)
    (B : ℕ → Job) (hv : ∀ j ∈ range J, (B j).Valid j D) :
    (∑ j ∈ range J, quota j (batch c d (B j) j)) +
      quota J (rebuild c d) + (J+1 : ℝ) * (c*d) ≤ constant c D * d^2 := by
  have hd0 : 0 < d := by linarith
  have hm : 0 ≤ mult D := by unfold mult; positivity
  have hs : (∑ j ∈ range J, quota j (batch c d (B j) j)) ≤
      c * d^2 * mult D * (∑' j, term j) + J := by
    refine (sum_le_sum (fun j hj => batch_quota (d := d) hc (hv j hj))).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (term_summable.sum_le_tsum _ (fun j _ => term_nonneg j)) (by positivity)) _
  have hn : (J+1 : ℝ) ≤ 2*d := by
    have hu : (J+1 : ℝ) ≤ (2:ℝ)^J := by
      exact_mod_cast (show J + 1 ≤ (2:ℕ)^J from Nat.lt_two_pow_self)
    have hsq : Real.sqrt d ≤ d := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hd
        (show (1:ℝ)/2 ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
    linarith
  have ht := rebuild_quota hc hd hlo
  have hsetup := mul_le_mul_of_nonneg_right hn (show 0 ≤ c*d by positivity)
  have hn' : (J+1 : ℝ) ≤ 2*d^2 := by nlinarith
  unfold constant
  linarith only [hs, ht, hsetup, hn']

/-- A legal input history. The actual row weights are exp(u t i).
The interval condition means that an identifier is never reused. -/
structure Trace (D : ℝ) where
  active : ℕ → Finset ℕ
  u : ℕ → ℕ → ℝ
  empty : active 0 = ∅
  single : ∀ t, (symmDiff (active t) (active (t+1))).card ≤ 1
  interval : ∀ {s p t i}, s ≤ p → p ≤ t → i ∈ active s → i ∈ active t → i ∈ active p
  step : ∀ t, ∑ i ∈ active t ∩ active (t+1), (u (t+1) i - u t i)^2 ≤ D^2

namespace Trace

variable {D : ℝ} (T : Trace D)

/-- The number of all additions and deletions between endpoint sets is
bounded by the elapsed number of slots. -/
theorem edit_bound {s t : ℕ} (h : s ≤ t) :
    (symmDiff (T.active s) (T.active t)).card ≤ t - s := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t h ih =>
    have htr : symmDiff (T.active s) (T.active (t+1)) ⊆
        symmDiff (T.active s) (T.active t) ∪ symmDiff (T.active t) (T.active (t+1)) :=
      symmDiff_triangle (T.active s) (T.active t) (T.active (t+1))
    exact (card_le_card htr).trans ((card_union_le _ _).trans
      ((Nat.add_le_add ih (T.single t)).trans (by omega)))

/-- A snapshot's stored log weight. The parameter r is its remaining
distance to the top level, and p is the input time of its parent. A
non-surviving identifier always receives its true weight. -/
def estimate : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, t, i => T.u t i
  | r+1, j, t, i =>
    let p := parent t (2^j)
    let w := estimate r (j+1) p i
    if i ∈ T.active p ∧ |T.u t i - w| ≤ Real.log (factor j) then w else T.u t i

theorem accurate (r j t i : ℕ) :
    |T.u t i - T.estimate r j t i| ≤ Real.log (factor j) := by
  have hp : 0 ≤ Real.log (factor j) := Real.log_nonneg (by
    unfold factor; exact le_add_of_nonneg_right (by positivity))
  cases r with
  | zero => simpa [estimate] using hp
  | succ r =>
    simp only [estimate]
    split
    · rename_i hh; exact hh.2
    · simpa using hp

/-- Convert an actual snapshot at level j with r further levels above
its parent to the local job model used in the arithmetic proof. -/
def job (r j t : ℕ) : Job :=
  let p := parent t (2^j)
  { start := t
    persistent := T.active p ∩ T.active t
    logs := fun a i => T.u (p+a) i
    inherited := T.estimate r (j+1) p
    edits := (symmDiff (T.active p) (T.active t)).card }

theorem valid (r j t : ℕ) : (T.job r j t).Valid j D := by
  let p := parent t (2^j)
  have hpt : p ≤ t := by
    rcases (parent_spec t (2^j) (by positivity)).2.1 with h|h <;> unfold p <;> omega
  constructor
  · exact T.edit_bound hpt
  · intro i _
    exact T.accurate r (j+1) p i
  · intro a ha
    have hau : a < t - p := mem_range.mp ha
    have hs : T.active p ∩ T.active t ⊆ T.active (p+a) ∩ T.active (p+a+1) := by
      intro i hi
      obtain ⟨hl,hr⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨T.interval (by omega) (by omega) hl hr,
        T.interval (by omega) (by omega) hl hr⟩
    change ∑ i ∈ T.active p ∩ T.active t, (T.u (p+(a+1)) i - T.u (p+a) i)^2 ≤ D^2
    rw [← Nat.add_assoc]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans (T.step _)

/-- A surviving row is copied unchanged unless it belongs to the exact
set of refreshed identifiers charged in the arithmetic bound. -/
theorem retained (r j t i : ℕ) (hi : i ∈ (T.job r j t).persistent)
    (hu : i ∉ (T.job r j t).changed j) :
    T.estimate (r+1) j t i = (T.job r j t).inherited i := by
  have hpt : parent t (2^j) ≤ t := by
    rcases (parent_spec t (2^j) (by positivity)).2.1 with h|h <;> omega
  have hl := (mem_inter.mp hi).1
  have he : |(T.job r j t).logs ((T.job r j t).age j) i - (T.job r j t).inherited i| ≤
      Real.log (factor j) := le_of_not_gt (fun hm => hu (mem_filter.mpr ⟨hi,hm⟩))
  simp only [job, Job.age, Nat.add_sub_of_le hpt] at he
  simp only [estimate, job, if_pos (And.intro hl he)]

/-- The ridge term and projected row coordinates of an arbitrary test
vector suffice to compare quadratic forms. -/
def form (t : ℕ) (u : ℕ → ℝ) (base : ℝ) (x : ℕ → ℝ) :=
  base + ∑ i ∈ T.active t, Real.exp (u i) * x i ^ 2

theorem form_le {t : ℕ} {u v : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (x : ℕ → ℝ)
    (huv : ∀ i, u i - v i ≤ Real.log 2) :
    T.form t u a x ≤ 2 * T.form t v a x := by
  unfold form
  rw [mul_add, mul_sum]
  apply add_le_add (by linarith)
  apply sum_le_sum
  intro i _
  have hx : u i ≤ Real.log 2 + v i := sub_le_iff_le_add.mp (huv i)
  have he := Real.exp_le_exp.mpr hx
  rw [Real.exp_add, Real.exp_log (by norm_num)] at he
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

/-- At the finest level, all quadratic forms are within a factor two,
simultaneously for all projected vectors and all nonnegative ridge terms. -/
theorem spectral (J t : ℕ) {a : ℝ} (ha : 0 ≤ a) (x : ℕ → ℝ) :
    T.form t (T.u t) a x / 2 ≤ T.form t (T.estimate J 0 t) a x ∧
    T.form t (T.estimate J 0 t) a x ≤ 2 * T.form t (T.u t) a x := by
  have hf : Real.log (factor 0) ≤ Real.log 2 :=
    Real.log_le_log (by norm_num [factor]) (by norm_num [factor])
  have he := fun i => abs_le.mp ((T.accurate J 0 t i).trans hf)
  constructor
  · rw [div_le_iff₀ (by norm_num), mul_comm]
    exact T.form_le ha x (fun i => (he i).2)
  · exact T.form_le ha x (fun i => by linarith [(he i).1])

theorem level_exists {d : ℝ} (hd : 1 ≤ d) :
    ∃ J : ℕ, Real.sqrt d ≤ (2:ℝ)^J ∧ (2:ℝ)^J < 2 * Real.sqrt d := by
  have h : ∃ J : ℕ, Real.sqrt d ≤ (2:ℝ)^J := by
    obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (Real.sqrt d) (show (1:ℝ) < 2 by norm_num)
    exact ⟨J, hJ.le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases hJ : Nat.find h with
  | zero =>
    have hs : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd
    rw [pow_zero]
    linarith
  | succ j =>
    have hl : (2:ℝ)^j < Real.sqrt d := lt_of_not_ge (fun hh => by
      have := Nat.find_min' h hh
      omega)
    rw [pow_succ]
    linarith

/-- Combined result for an arbitrary history. The start of each active
job can be chosen independently, so the estimate also holds at every
actual slot. An idle level can be charged a hypothetical job at time zero.
The number of levels depends only on d. -/
theorem maintenance {c d : ℝ} (hc : 0 ≤ c) (hd : 1 ≤ d) :
    ∃ J : ℕ, (Real.sqrt d ≤ (2:ℝ)^J ∧ (2:ℝ)^J < 2 * Real.sqrt d) ∧
      (∀ (t : ℕ) (a : ℝ) (_ : 0 ≤ a) (x : ℕ → ℝ),
        T.form t (T.u t) a x / 2 ≤ T.form t (T.estimate J 0 t) a x ∧
        T.form t (T.estimate J 0 t) a x ≤ 2 * T.form t (T.u t) a x) ∧
      (∀ start : ℕ → ℕ,
        (∑ j ∈ range J, quota j (batch c d (T.job (J-(j+1)) j (start j)) j)) +
          quota J (rebuild c d) + (J+1 : ℝ) * (c*d) ≤ constant c D * d^2) := by
  obtain ⟨J,hlo,hhi⟩ := level_exists hd
  refine ⟨J, ⟨hlo,hhi⟩, fun t _ ha x => T.spectral J t ha x, fun start => ?_⟩
  exact slot_bound hc hd hlo hhi (fun j => T.job (J-(j+1)) j (start j))
    (fun j _ => T.valid _ _ _)

end Trace

/-!
## Tiling costs

Here c*s²*s^(2/5) bounds a square multiply-and-add or a positive
definite inverse of size s. For a batch of width r ≤ d, the rectangular
matrix products take B², B, B² tile multiplications with B = ceil(d/r).
We also allow B² more tiles to form the skinny product with the inner
inverse, one tile for the inner inverse itself, and dense copying charged
separately. Widths greater than d use a rebuild.
-/

def tiles (d r : ℝ) : ℝ := (⌈d/r⌉₊ : ℝ)

def updateCost (c d r : ℝ) :=
  if r = 0 then 0 else
  if r ≤ d then (3 * tiles d r ^ 2 + tiles d r + 1) * rebuild c r
  else rebuild c d

theorem tiles_bound {d r : ℝ} (hr : 0 < r) (hrd : r ≤ d) :
    (3 * tiles d r ^ 2 + tiles d r + 1) * r^2 ≤ 15 * d^2 := by
  have hd := hr.trans_le hrd
  have h : tiles d r ≤ d/r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htr : tiles d r * r ≤ 2*d := by
    have hu := mul_le_mul_of_nonneg_right h hr.le
    rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at hu
    linarith
  have ht0 : 0 ≤ tiles d r := by unfold tiles; positivity
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ tiles d r * r) htr 2
  have h3 := mul_le_mul htr hrd hr.le (by positivity)
  have h4 := pow_le_pow_left₀ hr.le hrd 2
  linarith only [h2,h3,h4]

theorem updateCost_le {c d r R : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hR : r ≤ R) :
    updateCost c d r ≤ 15 * c * d^2 * R^((2:ℝ)/5) := by
  have hR0 := hr.trans hR
  unfold updateCost
  split
  · positivity
  · rename_i hne
    split
    · rename_i hrd
      have ht0 : 0 ≤ tiles d r := by unfold tiles; positivity
      have h := tiles_bound (lt_of_le_of_ne hr (Ne.symm hne)) hrd
      unfold rebuild
      calc
        _ = c * ((3 * tiles d r ^ 2 + tiles d r + 1) * r^2) * r^((2:ℝ)/5) := by ring
        _ ≤ c * (15 * d^2) * R^((2:ℝ)/5) := by gcongr
        _ = _ := by ring
    · rename_i hrd
      have h := (not_le.mp hrd).le.trans hR
      unfold rebuild
      have hc' : c ≤ 15*c := by linarith
      gcongr

/-- Two batches of widths at most the charged row count, plus a dense
copy. The slot budget with constant 30*c covers these actual tile costs. -/
theorem tile_budget {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (b : Job) (j r₁ r₂ : ℕ) (h₁ : r₁ ≤ b.rank j) (h₂ : r₂ ≤ b.rank j) :
    c*d^2 + updateCost c d r₁ + updateCost c d r₂ ≤
      (2:ℝ)^j * quota j (batch (30*c) d b j) := by
  have h₁' : (r₁:ℝ) ≤ b.rank j := by exact_mod_cast h₁
  have h₂' : (r₂:ℝ) ≤ b.rank j := by exact_mod_cast h₂
  refine le_trans ?_ (quota_covers _ _)
  unfold batch
  linarith only [updateCost_le hc hd (Nat.cast_nonneg r₁) h₁',
    updateCost_le hc hd (Nat.cast_nonneg r₂) h₂', mul_nonneg hc (sq_nonneg d)]

namespace Trace
variable {D : ℝ} (T : Trace D)

/-- Width of the downdate from the parent, including rows to be
replaced. -/
def removed (r j t : ℕ) :=
  (T.active (parent t (2^j)) \ T.active t).card + ((T.job r j t).changed j).card

/-- Width of the update to the child, including the same replacements. -/
def inserted (r j t : ℕ) :=
  (T.active t \ T.active (parent t (2^j))).card + ((T.job r j t).changed j).card

theorem widths (r j t : ℕ) :
    T.removed r j t + T.inserted r j t = (T.job r j t).rank j := by
  let A := T.active (parent t (2^j))
  let B := T.active t
  have hu : symmDiff A B = (A \ B) ∪ (B \ A) := by
    ext i
    simp [mem_symmDiff]
  have hdis : Disjoint (A \ B) (B \ A) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have h : (T.job r j t).edits = (A \ B).card + (B \ A).card := by
    change (symmDiff A B).card = _
    rw [hu, card_union_of_disjoint hdis]
  unfold removed inserted Job.rank
  rw [h]
  unfold A B
  omega

theorem sufficient {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (r j t : ℕ) :
    c*d^2 + updateCost c d (T.removed r j t) + updateCost c d (T.inserted r j t) ≤
      (2:ℝ)^j * quota j (batch (30*c) d (T.job r j t) j) := by
  have h := T.widths r j t
  exact tile_budget hc hd _ _ _ _ (by omega) (by omega)

end Trace

/-- Eliminate a fifth root from the comparison with an integer quota. -/
theorem root_test {b r z : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    b * r ^ ((2:ℝ)/5) ≤ z ↔ 0 ≤ z ∧ b^5 * r^2 ≤ z^5 := by
  have hp : 0 ≤ b * r ^ ((2:ℝ)/5) := by positivity
  have hh : (b * r ^ ((2:ℝ)/5)) ^ 5 = b^5 * r^2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hr]
    norm_num
  rw [← hh]
  constructor
  · intro h
    exact ⟨hp.trans h, pow_le_pow_left₀ hp h 5⟩
  · rintro ⟨hz,h⟩
    exact (pow_le_pow_iff_left₀ hp hz (by norm_num : (5:ℕ) ≠ 0)).mp h

/-- Testing if n operations per slot suffice uses integer powers and
comparisons only. In particular no fractional power, floor or logarithm
primitive is needed to search for the smallest such integer. -/
theorem batch_test {c d : ℝ} (hc : 0 ≤ c) (b : Job) (j n : ℕ) :
    quota j (batch c d b j) ≤ (n:ℝ) ↔
      0 ≤ n * (2:ℝ)^j - c*d^2 ∧
      (c*d^2)^5 * (b.rank j : ℝ)^2 ≤ (n * (2:ℝ)^j - c*d^2)^5 := by
  unfold quota batch
  rw [Nat.cast_le, Nat.ceil_le, div_le_iff₀ (by positivity), mul_add, mul_one, add_comm,
    ← le_sub_iff_add_le]
  exact root_test (by positivity) (by positivity)

theorem rebuild_test {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (J n : ℕ) :
    quota J (rebuild c d) ≤ (n:ℝ) ↔
      (c*d^2)^5 * d^2 ≤ (n * (2:ℝ)^J)^5 := by
  unfold quota rebuild
  rw [Nat.cast_le, Nat.ceil_le, div_le_iff₀ (by positivity), root_test (by positivity) hd,
    and_iff_right (by positivity)]

theorem most_recent {t k p : ℕ} (hk : 0 < k) (hp : 2*k ∣ p) (hr : p + 2*k ≤ t) :
    p ≤ parent t k := by
  by_contra! h
  have hh := parent_spec t k hk
  have hg := disjoint_jobs hh.1 hp h
  omega

/-- Selection of the job active at slot u for any given period k.
At the beginning, time zero is the empty state. -/
def start (u k : ℕ) := k * (u / k)

theorem start_spec (u k : ℕ) (hk : 0 < k) :
    k ∣ start u k ∧ start u k ≤ u ∧ u < start u k + k := by
  unfold start
  exact ⟨dvd_mul_right _ _, Nat.mul_div_le u k, by
    have := Nat.div_add_mod u k
    have := Nat.mod_lt u hk
    omega⟩

/-- The test in log coordinates is exactly a pair of comparisons between
the original weights, whose logarithms are x and y. -/
theorem weight_test (x y : ℝ) (j : ℕ) :
    |x - y| ≤ Real.log (factor j) ↔
      Real.exp y ≤ factor j * Real.exp x ∧ Real.exp x ≤ factor j * Real.exp y := by
  have hp : 0 < factor j := by unfold factor; positivity
  have h (u v : ℝ) : Real.exp u ≤ factor j * Real.exp v ↔ u ≤ Real.log (factor j) + v := by
    rw [← Real.exp_le_exp (x := u) (y := Real.log (factor j) + v), Real.exp_add, Real.exp_log hp]
  rw [h, h, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

namespace Trace
variable {D : ℝ} (T : Trace D)

/-- Combined tiling and worst-case quota bound. For every history there
is a depth J with a slot budget and the following guarantees.
* The weighted quadratic form at each query has the required accuracy.
* Every update's assigned quota pays for the stated square-block cost model.
* Every top-level rebuild's quota pays for its square-block cost.
* For every slot u the sum across all levels, with simultaneous setup,
  is bounded by an explicit dimension-independent multiple of d².

The bound assumes that multiplying and accumulating a square block, or
inverting a positive definite square block, costs at most c*s^(12/5)
on a block of side s. It does not derive this algorithmic premise. -/
theorem scheduled_maintenance {c d : ℝ} (hc : 0 ≤ c) (hd : 1 ≤ d) :
    ∃ J : ℕ, (Real.sqrt d ≤ (2:ℝ)^J ∧ (2:ℝ)^J < 2 * Real.sqrt d) ∧
      (∀ (t : ℕ) (a : ℝ) (_ : 0 ≤ a) (x : ℕ → ℝ),
        T.form t (T.u t) a x / 2 ≤ T.form t (T.estimate J 0 t) a x ∧
        T.form t (T.estimate J 0 t) a x ≤ 2 * T.form t (T.u t) a x) ∧
      (∀ j < J, ∀ t : ℕ,
        c*d^2 + updateCost c d (T.removed (J-(j+1)) j t) +
          updateCost c d (T.inserted (J-(j+1)) j t) ≤
          (2:ℝ)^j * quota j (batch (30*c) d (T.job (J-(j+1)) j t) j)) ∧
      rebuild (30*c) d ≤ (2:ℝ)^J * quota J (rebuild (30*c) d) ∧
      (∀ u : ℕ,
        (∑ j ∈ range J, quota j (batch (30*c) d (T.job (J-(j+1)) j (start u (2^j))) j)) +
          quota J (rebuild (30*c) d) + (J+1 : ℝ) * (30*c*d) ≤ constant (30*c) D * d^2) := by
  obtain ⟨J, hJ, hs, hb⟩ := T.maintenance (show 0 ≤ 30*c by positivity) hd
  exact ⟨J, hJ, hs, fun _ _ _ => T.sufficient hc (by linarith) _ _ _,
    quota_covers _ _, fun u => hb (fun j => start u (2^j))⟩

end Trace
end Feasibility.Schedule


namespace Feasibility.Schedule

/-- At child launch times the general strict 4k bound sharpens to 3k. -/
theorem launch_age {k t : ℕ} (hk : 0 < k) (ht : k ∣ t) :
    t - parent t k ≤ 3*k := by
  obtain ⟨hp, _, hu⟩ := parent_spec t k hk
  have hp' : k ∣ parent t k := dvd_trans (dvd_mul_left k 2) hp
  have htk : k ∣ (parent t k + 3*k) := dvd_add hp' (dvd_mul_left _ _)
  by_contra! h
  have hh := disjoint_jobs htk ht (by omega)
  omega

/-- The explicit refresh bound of the paper for actual job launches. -/
theorem Job.launch_refresh {j : ℕ} {D : ℝ} (b : Job) (h : b.Valid j D)
    (ht : 2^j ∣ b.start) :
    ((b.changed j).card : ℝ) ≤
      225 * D^2 * ((2:ℝ)^j)^2 * ((j:ℝ)+1)^2 * ((j:ℝ)+2)^2 := by
  have ha : (b.age j : ℝ) ≤ 3 * (2:ℝ)^j := by
    unfold age
    exact_mod_cast launch_age (by positivity) ht
  have he := pow_le_pow_left₀ (by positivity) ha 2
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg (gapDen j * D))
  apply (b.changed_le h).trans
  unfold gapDen at *
  linarith only [hh]

end Feasibility.Schedule
