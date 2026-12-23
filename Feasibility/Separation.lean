import Feasibility.FirstFailure
import Feasibility.Profile

/-! # Nested intervals for the separation problem (Table 1)

Use an intersection of threshold halfspaces as the feasible set. It
contains the promised ball. This lets the first-failed-test oracle stop
immediately on passing all tests. The proof uses the hypercube edge
argument rather than a probabilistic conditioning of the transcript.
-/
noncomputable section
namespace Feasibility.Separation
open Edges Finset MeasureTheory
open scoped RealInnerProductSpace
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Idx (m S : ℕ) := Fin S ×ₗ Fin m
abbrev Bits (m S : ℕ) := World (Idx m S)

variable {m S n : ℕ} {r : ℝ}

def sign (b : Bool) : ℝ := if b then 1 else -1
@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
@[simp] theorem neg_sign (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

def radius (r : ℝ) (S k : ℕ) : ℝ := r * 4^(S-k)
theorem radius_step (r : ℝ) {k : ℕ} (h : k < S) :
    radius r S k = 4 * radius r S (k+1) := by
  unfold radius
  rw [show S-k = S-(k+1)+1 by omega, pow_succ]
  ring

theorem radius_min (hr : 0 < r) (S k : ℕ) : r ≤ radius r S k :=
  le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))

def mid (r : ℝ) (w : Bits m S) (i : Fin m) : ℕ → ℝ
  | 0 => 0
  | k + 1 => mid r w i k + if hk : k < S then
      3 * radius r S (k+1) * sign (w (toLex (⟨k,hk⟩, i))) else 0

theorem nested (hr : 0 < r) (w : Bits m S) (i : Fin m) {s t : ℕ} (h : s ≤ t) (ht : t ≤ S) :
    |mid r w i t - mid r w i s| + radius r S t ≤ radius r S s := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hk : k < S := ht
    have hh := ih hk.le
    rw [radius_step r hk] at hh
    rw [mid, dif_pos hk, add_sub_right_comm]
    apply le_trans (add_le_add_right (abs_add_le _ _) _)
    rw [abs_mul, abs_sign, mul_one, abs_of_nonneg (by
      have := radius_min hr S (k+1)
      linarith : 0 ≤ 3 * radius r S (k+1))]
    linarith only [hh]

theorem commonMid (r : ℝ) (w : Bits m S) (j : Idx m S) (i : Fin m) (k : ℕ)
    (hk : k ≤ (ofLex j).1.val) : mid r (toggle j w) i k = mid r w i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs : k < S := lt_trans hk (ofLex j).1.isLt
    have hj : toLex (⟨k,hs⟩, i) < j := Prod.Lex.lt_iff.mpr (Or.inl hk)
    rw [mid, mid, dif_pos hs, dif_pos hs, ih (by omega)]
    simp only [toggle, if_neg hj.ne]

def normal (e : Fin m ↪ Fin n) (w : Bits m S) (j : Idx m S) : E n :=
  EuclideanSpace.single (e (ofLex j).2) (sign (w j))

def offset (r : ℝ) (w : Bits m S) (j : Idx m S) : ℝ :=
  sign (w j) * mid r w (ofLex j).2 (ofLex j).1.val + r

theorem normal_eval (e : Fin m ↪ Fin n) (w : Bits m S) (j : Idx m S) (x : E n) :
    ⟪normal e w j, x⟫ = sign (w j) * x (e (ofLex j).2) := by
  simp [normal, EuclideanSpace.inner_single_left, mul_comm]

def tests (e : Fin m ↪ Fin n) (hr : 0 < r) (S : ℕ) : Tests (Idx m S) (E n) where
  a := normal e
  d := offset r
  unit w j := by simp [normal, EuclideanSpace.norm_single]
  past w i j h := by
    have hp : (ofLex j).1.val ≤ (ofLex i).1.val := Prod.Lex.monotone_fst j i h.le
    have hh := commonMid r w i (ofLex j).2 _ hp
    have ht : toggle i w j = w j := by simp [toggle, h.ne]
    simp only [normal, offset, ht, hh, and_self]
  incompatible w i x := by
    simp only [normal_eval, offset, commonMid r w i _ _ le_rfl]
    have ht : toggle i w i = !(w i) := by simp [toggle]
    rw [ht, neg_sign]
    intro hx
    linarith

def center (e : Fin m ↪ Fin n) (r : ℝ) (w : Bits m S) : E n :=
  ∑ i, EuclideanSpace.single (e i) (mid r w i S)

theorem center_eval (e : Fin m ↪ Fin n) (r : ℝ) (w : Bits m S) (i : Fin m) :
    center e r w (e i) = mid r w i S := by
  have hh (u : E n) : u (e i) = ⟪EuclideanSpace.single (e i) (1:ℝ),u⟫ := by
    simp [EuclideanSpace.inner_single_left]
  rw [hh (center e r w), center, inner_sum]
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, e.injective.eq_iff]

theorem center_sq (e : Fin m ↪ Fin n) (hr : 0 < r) (w : Bits m S) :
    ‖center e r w‖^2 ≤ m * (r*4^S)^2 := by
  have hb (i : Fin m) : (mid r w i S)^2 ≤ (r*4^S)^2 := by
    have h := nested hr w i (Nat.zero_le S) le_rfl
    simp only [mid, sub_zero, radius, Nat.sub_self, pow_zero, mul_one, Nat.sub_zero] at h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; unfold center
  rw [sum_inner]
  simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, center_eval,
    ← sq]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hb i)

theorem ball (e : Fin m ↪ Fin n) (hr : 0 < r) (w : Bits m S) (x : E n)
    (hx : ‖x - center e r w‖ ≤ r) : x ∈ (tests e hr S).region w := by
  intro j
  let k := (ofLex j).1
  let i := (ofLex j).2
  have h := nested hr w i k.isLt le_rfl
  rw [mid, dif_pos k.isLt] at h
  change |mid r w i S - (mid r w i k.val + 3 * radius r S (k.val+1) *
    sign (w j))| + radius r S S ≤ radius r S (k.val+1) at h
  have hx' := (PiLp.norm_apply_le (x - center e r w) (e i)).trans hx
  rw [Real.norm_eq_abs, PiLp.sub_apply, center_eval] at hx'
  change offset r w j ≤ ⟪normal e w j,x⟫
  rw [normal_eval]
  change sign (w j) * mid r w i k.val + r ≤ sign (w j) * x (e i)
  have hl := radius_min hr S (k.val+1)
  have hm := radius_min hr S S
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |mid r w i S - (mid r w i k.val + 3 *
      radius r S (k.val+1) * sign (w j))| ≤ radius r S (k.val+1) - radius r S S by
        linarith only [h])
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx'
  cases hs : w j <;> simp only [hs, sign, Bool.false_eq_true, if_false, if_true] at h₁ h₂ ⊢ <;>
    linarith

/-- The nonempty promise subclass of Definition 2.1, with measurable replies. -/
structure Valid (D r : ℝ) (o : E n → Option (E n)) : Prop where
  convex : Convex ℝ {x | o x = none}
  ball : ∃ c, ‖c‖ ≤ D ∧ ∀ x, ‖x - c‖ ≤ r → o x = none
  reject : ∀ x a, o x = some a → ‖a‖ = 1 ∧ ∀ y, o y = none → 0 ≤ ⟪a,y-x⟫
  measurable : ∀ U, MeasurableSet[borel (E n)] (o ⁻¹' U)

theorem valid (e : Fin m ↪ Fin n) (hr : 0 < r) (w : Bits m S) {D : ℝ}
    (hD : 0 ≤ D) (hw : m * (r*4^S)^2 ≤ D^2) :
    Valid D r ((tests e hr S).oracle w) := by
  let T := tests e hr S
  have he : {x | T.oracle w x = none} = T.region w := Set.ext (T.accepts w)
  constructor
  · rw [he]
    exact T.convex w
  · refine ⟨center e r w, (sq_le_sq₀ (norm_nonneg _) hD).mp
      ((center_sq e hr w).trans hw), fun x hx => ?_⟩
    exact (T.accepts w x).mpr (ball e hr w x hx)
  · intro x a h
    obtain ⟨hu,hh⟩ := T.separates w x a h
    exact ⟨hu,fun y hy => (hh y ((T.accepts w y).mp hy)).le⟩
  · letI : MeasurableSpace (E n) := borel (E n)
    letI : BorelSpace (E n) := ⟨rfl⟩
    exact T.fibers w

/-- An unrestricted adaptive program. At a fixed seed its next action depends on
all previous replies. The right branch returns a point or reports no ball. -/
abbrev Program (X : Type*) := List (Option X) → X ⊕ Option X

/-- Finite successful computations on inputs satisfying the ball promise.
A successful output need not be a point queried previously. -/
inductive Wins {X : Type*} (o : X → Option X) (p : Program X) :
    List (Option X) → ℕ → Prop
  | output {h x} (act : p h = .inr (some x)) (good : o x = none) : Wins o p h 0
  | query {h x k} (act : p h = .inl x) (next : Wins o p (o x :: h) k) : Wins o p h (k+1)

def follow {X : Type*} [Zero X] (p : Program X) : Policy X :=
  fun l => (p (l.map some)).elim id (fun x => x.getD 0)

theorem hit_of_wins {X : Type*} [Zero X] {o : X → Option X} {p : Program X}
    (l : List X) {k : ℕ} (h : Wins o p (l.map some) k) : hit o (follow p) l (k+1) := by
  induction k generalizing l with
  | zero =>
    cases h with
    | output act good => simp [hit, follow, act, good]
  | succ k ih =>
    cases h with
    | @query _ x _ act next =>
      have he : follow p l = x := by simp [follow, act]
      rw [hit, he]
      cases ho : o x with
      | none => exact True.intro
      | some a =>
        rw [ho] at next
        exact ih (a :: l) next

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D Q : ℝ} {p : Ω → Program (E n)}

/-- Measurable success of probability at least 2/3 and expected budget Q,
on each fixed oracle. Costs on successful tapes count the actual calls.
One can even set the cost to zero on all unsuccessful tapes. -/
def Solves (μ : Measure Ω) (p : Ω → Program (E n)) (D r Q : ℝ) : Prop :=
  ∀ o, Valid D r o → ∃ (A : Set Ω) (N : Ω → ℕ),
    MeasurableSet A ∧ Integrable (fun ω => (N ω : ℝ)) μ ∧ 2/3 ≤ μ.real A ∧
    (∫ ω, (N ω : ℝ) ∂μ) ≤ Q ∧ (∀ᵐ ω ∂μ, ω ∈ A → Wins o (p ω) [] (N ω))

theorem finite_lower (hr : 0 < r) (hD : 0 ≤ D) (hm : m ≤ n)
    (hw : m * (r*4^S)^2 ≤ D^2) (hp : Solves μ p D r Q) : (m:ℝ) * S ≤ 6 * (1 + Q) := by
  let e := Fin.castLEEmb hm
  let T := tests e hr S
  choose A N hA hN hs hq hu using fun w : Bits m S =>
    hp (T.oracle w) (valid e hr w hD hw)
  have hh := randomized T.charging (fun ω => follow (p ω)) A N Q hA hN hs hq
    (fun w => by
      filter_upwards [hu w] with ω ho
      exact fun ha => hit_of_wins [] (ho ha))
  simpa only [Idx, Fintype.card_lex, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, mul_comm (S:ℝ)] using hh

open Profile

/-- Enough coordinates and levels at every nontrivial precision. -/
theorem packing (hn : 0 < n) {v : ℝ} (hv : 16 ≤ v) :
    ∃ m S : ℕ, m ≤ n ∧ (m:ℝ) * 16^S ≤ v ∧ cost n v ≤ 32 * (m:ℝ) * S := by
  let k := ⌊v/16⌋₊
  let m := min n k
  have hk : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hm : 0 < m := lt_min hn hk
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmv : (m:ℝ) ≤ v/16 := le_trans (Nat.cast_le.mpr (min_le_right n k))
    (Nat.floor_le (by linarith))
  have h1 : 16 ≤ v / (m:ℝ) := (le_div_iff₀ hm').mpr (by linarith)
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (v/(m:ℝ)) (by norm_num : (1:ℝ)<16)
  have hex : ∃ t : ℕ, v / (m:ℝ) < 16^t := ⟨l,hl⟩
  let S := Nat.find hex - 1
  have hF : v / (m:ℝ) < 16^Nat.find hex := Nat.find_spec hex
  have hf : 1 < Nat.find hex := by
    by_contra! h
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) h
    rw [pow_one] at this
    linarith
  have hs : 1 ≤ S := by unfold S; omega
  have hs' : (1:ℝ) ≤ S := by exact_mod_cast hs
  have hlow : (16:ℝ)^S ≤ v/m := le_of_not_gt (Nat.find_min hex (by unfold S; omega))
  refine ⟨m,S,min_le_left _ _, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hm').mp hlow
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  by_cases he : n ≤ k
  · have eq : n = m := (min_eq_left he).symm
    rw [eq, cost]
    rw [show Nat.find hex = S+1 by unfold S; omega] at hF
    have hlog := Real.log_le_log (by linarith : 0 < 1 + v/m)
      (show 1 + v/m ≤ 2 * 16^(S+1) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_add,
      Nat.cast_one] at hlog
    have h16 : Real.log 16 ≤ 15 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have h : Real.log (1 + v/m) ≤ 32 * S := by
      linarith only [hlog, hs', h2, mul_le_mul_of_nonneg_left h16
        (by positivity : 0 ≤ (S:ℝ)+1)]
    linarith only [mul_le_mul_of_nonneg_left h hm'.le]
  · have heq : m = k := min_eq_right (le_of_not_ge he)
    have hfloor : v/16 < (m:ℝ)+1 := by rw [heq]; exact Nat.lt_floor_add_one _
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have h := (sandwich hn' (by linarith : 0 ≤ v)).2
    linarith only [h, hm1, hfloor, mul_le_mul_of_nonneg_left hs' hm'.le]

/-- The separation row of Theorem 2.4. No simulation, disclosure-tree,
matrix, cost-per-step, dimension-regime, or asymptotic assumptions. -/
theorem query_lower (hn : 0 < n) (hr : 0 < r) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hp : Solves μ p D r Q) : 1 + cost n (D^2 / r^2) ≤ 193 * (1 + Q) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rcases le_total (D^2/r^2) 16 with h|h
  · linarith [coarse hn' (by positivity) h hQ]
  obtain ⟨m,S,hm,hw,hc⟩ := packing hn h
  have he : (m:ℝ) * (r*4^S)^2 ≤ D^2 := by
    rw [mul_pow, ← pow_mul, mul_comm S, pow_mul]
    norm_num
    linarith only [(le_div_iff₀ (by positivity : 0 < r^2)).mp hw]
  linarith only [hQ, hc, finite_lower hr hD hm he hp]

end Feasibility.Separation
