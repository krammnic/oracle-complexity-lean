import Feasibility.EfficientIdeal

/-!
# Arithmetic and comparison-only iteration cutoff

The two loops use repeated doubling and integer increments. The
well-founded measure uses a least-index proof, which has no role in the
loop body. Neither a logarithm nor a ceiling is needed in that body.
-/
noncomputable section
namespace Feasibility.Efficient
open Profile Progress

namespace Counter

variable {f : ℝ → ℝ} {x y : ℝ}

def Reach (f : ℝ → ℝ) (x y : ℝ) := ∃ k : ℕ, x ≤ f^[k] y

theorem later (h : Reach f x y) (hxy : ¬ x ≤ y) : Reach f x (f y) := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => exact False.elim (hxy hk)
  | succ k => exact ⟨k,hk⟩

theorem succ (h : Reach f x y) (hxy : ¬ x ≤ y) :
    Nat.find h = Nat.find (later h hxy) + 1 := by
  refine le_antisymm (Nat.find_min' h (Nat.find_spec (later h hxy))) ?_
  have hs := Nat.find_spec h
  cases hk : Nat.find h with
  | zero => rw [hk] at hs; exact False.elim (hxy hs)
  | succ k =>
    rw [hk] at hs
    exact Nat.succ_le_succ (Nat.find_min' _ hs)

/-- One comparison, then one update and one counter increment if necessary. -/
def seek (f : ℝ → ℝ) (x y : ℝ) (h : Reach f x y) : ℕ :=
  if hxy : x ≤ y then 0 else seek f x (f y) (later h hxy) + 1
termination_by Nat.find h
decreasing_by rw [succ h hxy]; exact Nat.lt_succ_self _

theorem seek_eq {y : ℝ} (h : Reach f x y) : seek f x y h = Nat.find h := by
  rw [seek]
  split
  · rename_i hxy
    exact (Nat.eq_zero_of_le_zero (Nat.find_min' h (show x ≤ f^[0] y from hxy))).symm
  · rename_i hxy
    rw [seek_eq (later h hxy), succ h hxy]
termination_by Nat.find h
decreasing_by rename_i hxy; rw [succ h hxy]; exact Nat.lt_succ_self _

theorem doubling (k : ℕ) : (fun z : ℝ => z+z)^[k] 1 = (2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, mul_two]

theorem increment (k : ℕ) : (fun z : ℝ => z+1)^[k] 0 = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ]

def doubles (x : ℝ) : ℕ := seek (fun z => z+z) x 1 (by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)
  exact ⟨k, by rw [doubling]; exact hk.le⟩)

def integer (x : ℝ) : ℕ := seek (fun z => z+1) x 0
  ⟨⌈x⌉₊, by rw [increment]; exact Nat.le_ceil _⟩

theorem integer_eq (x : ℝ) : integer x = ⌈x⌉₊ := by
  rw [integer, seek_eq]
  generalize_proofs h
  apply le_antisymm
  · apply Nat.find_min'
    rw [increment]
    exact Nat.le_ceil x
  · apply Nat.ceil_le.mpr
    rw [← increment]
    exact Nat.find_spec h

theorem doubles_spec (x : ℝ) :
    x ≤ (2:ℝ)^doubles x ∧ ∀ k < doubles x, (2:ℝ)^k < x := by
  rw [doubles, seek_eq]
  generalize_proofs _ h
  constructor
  · rw [← doubling]
    exact Nat.find_spec h
  · intro k hk
    rw [← doubling]
    exact lt_of_not_ge (Nat.find_min h hk)

theorem doubles_bounds (hx : 2 ≤ x) :
    Real.log x ≤ (doubles x : ℝ) ∧ (doubles x : ℝ) ≤ 4 * Real.log x := by
  obtain ⟨hu,hl⟩ := doubles_spec x
  have hp : 0 < x := by linarith
  have htwo : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have htwo' : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  constructor
  · have h := Real.log_le_log hp hu
    rw [Real.log_pow] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) htwo')
  · cases he : doubles x with
    | zero => linarith [show x ≤ 1 by simpa [he] using hu]
    | succ k =>
      have hk := hl k (by omega)
      have h := Real.log_lt_log (by positivity) hk
      rw [Real.log_pow] at h
      rw [Nat.cast_succ]
      linarith only [h, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg k),
        htwo, Real.log_le_log (by norm_num) hx]

end Counter

variable {n v : ℝ}

def rounds (n v : ℝ) : ℕ := if v ≤ n then 0 else Counter.doubles (1+v/n)
def surrogate (n v : ℝ) : ℝ := if v ≤ n then v else n * rounds n v
def arithmeticCutoff (n v : ℝ) : ℕ :=
  Counter.integer (100 * scale / α * (1 + surrogate n v))

theorem surrogate_bounds (hn : 1 ≤ n) (hv : 0 ≤ v) :
    cost n v ≤ surrogate n v ∧ surrogate n v ≤ 4*cost n v ∧
    (rounds n v : ℝ) ≤ surrogate n v := by
  have hp : 0 < n := by linarith
  by_cases h : v ≤ n
  · have he := small hp hv h
    simp only [surrogate, rounds, if_pos h, Nat.cast_zero]
    exact ⟨he.2, by linarith [he.1], hv⟩
  · have hx : 2 ≤ 1+v/n := by
      have h1 : 1 ≤ v/n := (le_div_iff₀ hp).mpr (by simpa using (le_of_not_ge h : n ≤ v))
      linarith
    obtain ⟨hu,hl⟩ := Counter.doubles_bounds hx
    simp only [surrogate, rounds, if_neg h, cost]
    exact ⟨mul_le_mul_of_nonneg_left hu hp.le, by linarith only [mul_le_mul_of_nonneg_left hl hp.le],
      le_mul_of_one_le_left (by positivity) hn⟩

theorem idealSteps_le (hn : 1 ≤ n) (hv : 0 ≤ v) :
    idealSteps n v ≤ arithmeticCutoff n v := by
  have hs := scale_pos
  have ha : 0 < α := by norm_num [α,w,c]
  rw [arithmeticCutoff, Counter.integer_eq, idealSteps]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (add_le_add_left (surrogate_bounds hn hv).1 _) (by positivity))

theorem arithmeticCutoff_le (hn : 1 ≤ n) (hv : 0 ≤ v) :
    (arithmeticCutoff n v : ℝ) ≤ 4*idealFactor*(1+cost n v) := by
  have hs := scale_pos
  have ha : 0 < α := by norm_num [α,w,c]
  obtain ⟨_,hu,hr⟩ := surrogate_bounds hn hv
  have hpos := (Nat.cast_nonneg (α := ℝ) _).trans hr
  have hk := Nat.ceil_lt_add_one
    (show 0 ≤ 100*scale/α*(1+surrogate n v) by positivity)
  rw [arithmeticCutoff, Counter.integer_eq, idealFactor]
  linarith only [hk, hu, hpos, mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 100*scale/α by positivity), show 0 ≤ 100*scale/α by positivity]

/-- One update, test and increment per pass, two final tests, and a
constant allowance for setup and the branch. -/
def setupWork (n v : ℝ) := 12 + 3*((rounds n v : ℝ) + arithmeticCutoff n v)

theorem setupWork_le (hn : 1 ≤ n) (hv : 0 ≤ v) :
    setupWork n v ≤ (24 + 12*idealFactor)*(1+cost n v) := by
  obtain ⟨_,hu,hr⟩ := surrogate_bounds hn hv
  unfold setupWork
  linarith only [hu,hr,Nat.cast_nonneg (α := ℝ) (rounds n v), arithmeticCutoff_le hn hv]

end Feasibility.Efficient
