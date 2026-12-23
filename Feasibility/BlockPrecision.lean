import Feasibility.FixedReplay
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Low precision in the fixed-oracle model (Appendix E.1)

We count binary scalar arithmetic, square root, a zero test before
division, and a reply test. Each rejection computes one scale, then
shares it across the coordinate updates. The horizon is a precomputed
integer, as allowed by the model. No convexity is needed for the proof.
-/

noncomputable section
namespace Feasibility.BlockPrecision
open FixedReplay Real Filter
open scoped RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {ε R : ℝ}

/-- Leaves refer to available scalar words. A quotient is zero when
the denominator vanishes. Its charge includes the zero test. -/
inductive Expr
  | word (x : ℝ)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | root (x : Expr)
  | quotient (x y : Expr)

def Expr.eval : Expr → ℝ
  | .word x => x
  | .add x y => x.eval + y.eval
  | .sub x y => x.eval - y.eval
  | .mul x y => x.eval * y.eval
  | .root x => sqrt x.eval
  | .quotient x y => if y.eval = 0 then 0 else x.eval / y.eval

def Expr.cost : Expr → ℕ
  | .word _ => 0
  | .add x y | .sub x y | .mul x y => x.cost + y.cost + 1
  | .root x => x.cost + 1
  | .quotient x y => x.cost + y.cost + 2

def squares (a : Space n) : List (Fin n) → Expr
  | [] => .word 0
  | i :: is => .add (.mul (.word (a i)) (.word (a i))) (squares a is)

def scale (ε : ℝ) (a : Space n) :=
  Expr.quotient (.word ε) (.root (squares a (List.finRange n)))

def coordinate (x a : Space n) (s : ℝ) (i : Fin n) : Expr :=
  .sub (.word (x i)) (.mul (.word s) (.word (a i)))

/-- Evaluate the scale once. Its value is available as a word in every
coordinate expression. The second component charges both stages. -/
def update (ε : ℝ) (x a : Space n) : Space n × ℕ :=
  let s := scale ε a
  let y := coordinate x a s.eval
  ((WithLp.equiv 2 _).symm (fun i => (y i).eval), s.cost + ∑ i, (y i).cost)

theorem squares_eval (a : Space n) (l : List (Fin n)) :
    (squares a l).eval = (l.map fun i => a i ^ 2).sum := by
  induction l with
  | nil => rfl
  | cons i is ih => simp [squares, Expr.eval, ih, sq]

theorem squares_cost (a : Space n) (l : List (Fin n)) :
    (squares a l).cost = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons i is ih => simp only [squares, Expr.cost, ih, List.length_cons]; omega

theorem scale_eval (ε : ℝ) (a : Space n) : (scale ε a).eval = ε / ‖a‖ := by
  have h : (squares a (List.finRange n)).eval = ‖a‖ ^ 2 := by
    rw [squares_eval, ← List.sum_toFinset _ (List.nodup_finRange _),
      List.toFinset_finRange, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  simp only [scale, Expr.eval, h, sqrt_sq (norm_nonneg _)]
  split <;> simp_all

theorem update_eval (ε : ℝ) (x a : Space n) :
    (update ε x a).1 = x - (ε / ‖a‖) • a := by
  ext i
  simp [update, coordinate, Expr.eval, scale_eval]

theorem update_cost (ε : ℝ) (x a : Space n) :
    (update ε x a).2 = 4 * n + 3 := by
  simp [update, coordinate, Expr.cost, scale, squares_cost]
  omega

/-- Separating replies can use arbitrary scaling and offset. -/
def Oracle (O : Table (Space n)) (K : Set (Space n)) :=
  ∀ w, match O w with
    | none => w ∈ K
    | some c => Reject c w ∧ ∀ y ∈ K, ⟪c.a, y⟫ ≤ c.b

def Contains (K : Set (Space n)) (z : Space n) (ε : ℝ) :=
  ∀ y, ‖y - z‖ ≤ ε → y ∈ K

def InBox (K : Set (Space n)) (R : ℝ) :=
  ∀ y ∈ K, ∀ i, |y i| ≤ R

/-- Squared distance to every feasible center drops by at least ε².
A zero normal is impossible on rejection if the ball is present. -/
theorem descent {c : Cut (Space n)} {x z : Space n} (hε : 0 < ε)
    (hr : Reject c x) (hc : Covers c z ε) :
    ‖(update ε x c.a).1 - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - ε ^ 2 := by
  unfold Reject at hr
  have ha : c.a ≠ 0 := by
    intro h
    have hz := hc z (by simpa using hε.le)
    rw [h, inner_zero_left] at hr hz
    exact (not_lt_of_ge hz) hr
  have hp : 0 < ε / ‖c.a‖ := div_pos hε (norm_pos_iff.mpr ha)
  let v := (ε / ‖c.a‖) • c.a
  have hv : ‖v‖ = ε := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha)]
  have hsep := hc (z + v) (by rw [add_sub_cancel_left, hv])
  rw [inner_add_right] at hsep
  have hinner : ε ^ 2 ≤ ⟪x - z, v⟫ := by
    have h1 : ⟪c.a, v⟫ ≤ ⟪c.a, x - z⟫ := by
      rw [inner_sub_right]
      linarith
    have hs := mul_le_mul_of_nonneg_left h1 hp.le
    rw [← real_inner_smul_left, ← real_inner_smul_left] at hs
    change ⟪v, v⟫ ≤ ⟪v, x - z⟫ at hs
    rwa [real_inner_self_eq_norm_sq, hv, real_inner_comm] at hs
  rw [update_eval, sub_right_comm, norm_sub_sq_real]
  change ‖x - z‖ ^ 2 - 2 * ⟪x - z, v⟫ + ‖v‖ ^ 2 ≤ _
  rw [hv]
  linarith only [hinner]

theorem center_sq {K : Set (Space n)} {z : Space n} (hε : 0 < ε)
    (hk : InBox K R) (hz : Contains K z ε) : ‖z‖ ^ 2 ≤ n * (R - ε) ^ 2 := by
  have hc (i : Fin n) : ‖z i‖ ≤ R - ε := by
    have hp := hk _ (hz (z + EuclideanSpace.single i ε) (by
      rw [add_sub_cancel_left, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hε])) i
    have hm := hk _ (hz (z - EuclideanSpace.single i ε) (by
      rw [sub_right_comm, sub_self, zero_sub, norm_neg, EuclideanSpace.norm_single,
        Real.norm_eq_abs, abs_of_pos hε])) i
    simp only [PiLp.add_apply, PiLp.sub_apply, EuclideanSpace.single_apply,
      if_true, abs_le] at hp hm
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin n, (R - ε) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
    _ = _ := by simp

structure Result (n : ℕ) where
  answer : Option (Space n)
  T : ℕ
  Q : ℕ

/-- A call tests the membership tag. If rejected, charge the update
and continue with one fewer call available. -/
def run (O : Table (Space n)) (ε : ℝ) : ℕ → Space n → Result n
  | 0, _ => ⟨none, 0, 0⟩
  | k+1, x => match O x with
    | none => ⟨some x, 1, 1⟩
    | some c =>
      let u := update ε x c.a
      let t := run O ε k u.1
      ⟨t.answer, 1 + u.2 + t.T, 1 + t.Q⟩

def Correct (K : Set (Space n)) (ε : ℝ) (out : Result n) :=
  match out.answer with
  | none => ¬ ∃ z, Contains K z ε
  | some x => x ∈ K

theorem run_cost (O : Table (Space n)) (ε : ℝ) (k : ℕ) (x : Space n) :
    (run O ε k x).Q ≤ k ∧ (run O ε k x).T ≤ (4 * n + 4) * (run O ε k x).Q := by
  induction k generalizing x with
  | zero => simp [run]
  | succ k ih =>
    cases h : O x with
    | none => simp [run, h]
    | some c =>
      have hprev := ih (update ε x c.a).1
      simp only [run, h, update_cost, mul_add, mul_one]
      omega

theorem run_correct {O : Table (Space n)} {K : Set (Space n)}
    (hε : 0 < ε) (hO : Oracle O K) (k : ℕ) (x : Space n)
    (hstart : ∀ z, Contains K z ε → ‖x - z‖ ^ 2 < k * ε ^ 2) :
    Correct K ε (run O ε k x) := by
  induction k generalizing x with
  | zero =>
    rintro ⟨z, hz⟩
    have hb := hstart z hz
    simp only [Nat.cast_zero, zero_mul] at hb
    exact (not_lt_of_ge (sq_nonneg _)) hb
  | succ k ih =>
    have hv := hO x
    cases h : O x with
    | none => simpa [Correct, run, h] using hv
    | some c =>
      rw [h] at hv
      change Reject c x ∧ ∀ y ∈ K, ⟪c.a, y⟫ ≤ c.b at hv
      simp only [Correct, run, h]
      apply ih
      intro z hz
      have hs := hstart z hz
      rw [Nat.cast_succ, add_mul, one_mul] at hs
      exact (descent hε hv.1 (fun y hy => hv.2 y (hz y hy))).trans_lt (by linarith)

def budget (n : ℕ) (R ε : ℝ) := ⌊(n : ℝ) * (R / ε - 1) ^ 2⌋₊ + 1

def solve (O : Table (Space n)) (R ε : ℝ) := run O ε (budget n R ε) 0

theorem solve_correct {O : Table (Space n)} {K : Set (Space n)}
    (hε : 0 < ε) (hk : InBox K R) (hO : Oracle O K) :
    Correct K ε (solve O R ε) := by
  apply run_correct hε hO
  intro z hz
  rw [zero_sub, norm_neg]
  apply (center_sq hε hk hz).trans_lt
  have he : (n : ℝ) * (R - ε) ^ 2 = n * (R / ε - 1) ^ 2 * ε ^ 2 := by
    field_simp
  rw [he, budget, Nat.cast_succ]
  exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (sq_pos_of_pos hε)

/-- The precision ratio diverges along the positive integers. -/
def ratio (n : ℕ) := 1 + sqrt (log n)

theorem ratio_diverges : Tendsto ratio atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have ht : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (B^2))] with n hn
  have hs := sqrt_le_sqrt hn
  rw [sqrt_sq_eq_abs] at hs
  unfold ratio
  linarith [le_abs_self B]

theorem budget_bound (hn : 2 ≤ n) (hR : R / ε = ratio n) :
    (budget n R ε : ℝ) ≤ 2 * n * log (n * (R / ε)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 ≤ log n := log_nonneg (by linarith)
  have hlog : 1 ≤ n * log (n : ℝ) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hn0)
    rw [log_inv] at h
    have hh := mul_le_mul_of_nonneg_left h hn0.le
    rw [mul_sub, mul_inv_cancel₀ hn0.ne'] at hh
    linarith
  have hle : (n : ℝ) ≤ n * (R / ε) := by
    rw [hR, ratio, mul_add, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hn0.le (sqrt_nonneg _))
  have he : (R / ε - 1)^2 = log n := by
    rw [hR, ratio, add_sub_cancel_left, sq_sqrt hl]
  rw [budget, Nat.cast_succ, he]
  linarith only [Nat.floor_le (mul_nonneg hn0.le hl), hlog,
    mul_le_mul_of_nonneg_left (log_le_log hn0 hle) hn0.le]

/-- Uniform bounds on the counters, independent of which replies occur. -/
theorem solve_cost (O : Table (Space n)) (hn : 2 ≤ n) (hR : R / ε = ratio n) :
    ((solve O R ε).Q : ℝ) ≤ 2 * n * log (n * (R / ε)) ∧
    ((solve O R ε).T : ℝ) + n * (solve O R ε).Q ≤
      14 * (n : ℝ)^2 * log (n * (R / ε)) := by
  have h := run_cost O ε (budget n R ε) 0
  have hQ : ((solve O R ε).Q : ℝ) ≤ 2 * n * log (n * (R / ε)) :=
    (Nat.cast_le.mpr h.1).trans (budget_bound hn hR)
  have hT : ((solve O R ε).T : ℝ) ≤ (4 * (n : ℝ) + 4) * (solve O R ε).Q := by
    unfold solve
    exact_mod_cast h.2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨hQ, ?_⟩
  calc
    _ ≤ (4 * (n : ℝ) + 4 + n) * (solve O R ε).Q := by rw [add_mul]; exact add_le_add hT le_rfl
    _ ≤ 7 * n * (solve O R ε).Q :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    _ ≤ 7 * n * (2 * n * log (n * (R / ε))) := mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = _ := by ring

/-- In particular the algorithm succeeds on every fixed separation
function for a hidden ball in the box. The same code and horizon work
for all centers and all choices of the fixed map. -/
theorem fixed_ball {O : Table (Space n)} {z : Space n} (hε : 0 < ε)
    (hn : 2 ≤ n) (hR : R / ε = ratio n)
    (hbox : ∀ y : Space n, ‖y - z‖ ≤ ε → ∀ i, |y i| ≤ R)
    (hO : Valid O z ε) :
    (∃ y, (solve O R ε).answer = some y ∧ ‖y - z‖ ≤ ε) ∧
    ((solve O R ε).Q : ℝ) ≤ 2 * n * log (n * (R / ε)) ∧
    ((solve O R ε).T : ℝ) + n * (solve O R ε).Q ≤
      14 * (n : ℝ)^2 * log (n * (R / ε)) := by
  let K := {y : Space n | ‖y - z‖ ≤ ε}
  have ho : Oracle O K := by
    intro w
    have h := hO w
    cases he : O w <;> rw [he] at h <;> exact h
  have hc := solve_correct hε (show InBox K R from hbox) ho
  refine ⟨?_, solve_cost O hn hR⟩
  unfold Correct at hc
  cases he : (solve O R ε).answer with
  | none =>
    rw [he] at hc
    exact (hc ⟨z, fun _ hy => hy⟩).elim
  | some y =>
    rw [he] at hc
    exact ⟨y, rfl, hc⟩

end Feasibility.BlockPrecision
