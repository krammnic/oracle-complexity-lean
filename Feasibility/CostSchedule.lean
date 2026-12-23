import Feasibility.CostBlocks
import Feasibility.CostSnapshot

/-!
# Worst-case work of the inverse records

Each record contains a matrix and its own job's arithmetic charge. The only
input inherited from a parent in the matrix computation is the inverse, read
once that job is complete. The weights and identifiers use the schedule's
separate linear setup budget. If either batch is wider than the dimension we
rebuild directly, using the assumed linear bound on the active row count.
-/

noncomputable section
namespace Feasibility.Schedule
open Matrix Finset
open scoped Matrix

/-- A single coefficient accommodates both the direct and update branches. -/
def coeff (c K : ℝ) := 10 * c * (K + 1)

theorem coeff_lower {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) : 9*c ≤ coeff c K := by
  unfold coeff
  nlinarith

/-- Copy the result, scale columns, modify inner systems, and add or
subtract the two dense corrections. Each batch of m columns has m scale
factors, d*m scaled entries and an inner matrix of size m*m. -/
def entryCost (c d m n : ℝ) :=
  c * (d^2 + (m + d*m + m^2 + d^2) + (n + d*n + n^2 + d^2))

theorem entryCost_le {c K d m n : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hd : 1 ≤ d)
    (hm : 0 ≤ m) (hm' : m ≤ d) (hn : 0 ≤ n) (hn' : n ≤ d) :
    entryCost c d m n ≤ coeff c K * d^2 := by
  have h (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ d) : x + d*x + x^2 + d^2 ≤ 4*d^2 := by
    nlinarith [pow_le_pow_left₀ hx hx' 2, mul_le_mul_of_nonneg_left hx' (by linarith : 0 ≤ d)]
  calc
    _ ≤ c * (d^2 + 4*d^2 + 4*d^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (h _ hm hm')) (h _ hn hn')) hc
    _ = 9*c*d^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (coeff_lower hc hK) (sq_nonneg _)

/-- Work of an exact rebuild. Scaling one column costs a scalar operation
and one operation per coordinate. -/
theorem direct_le {c K d m : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hd : 1 ≤ d)
    (hm : 0 ≤ m) (hrows : m ≤ K*d) :
    Block.charge c d d m d + rebuild c d + c * (m + d*m + d^2) ≤ rebuild (coeff c K) d := by
  have hd0 : 0 < d := by linarith
  have ht : tiles m d ≤ K + 1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ m/d by positivity)).le.trans
      (add_le_add ((div_le_iff₀ hd0).mpr hrows) le_rfl)
  have hd1 : 1 ≤ d ^ ((2:ℝ)/5) := Real.one_le_rpow hd (by norm_num)
  have hw : 0 ≤ rebuild c d := by unfold rebuild; positivity
  have hm' : m ≤ K*d^2 := hrows.trans (mul_le_mul_of_nonneg_left (by nlinarith) hK)
  have hd' : d*m ≤ K*d^2 := by nlinarith [mul_le_mul_of_nonneg_left hrows hd0.le]
  unfold Block.charge
  rw [Block.tiles_self hd0, one_mul, mul_one]
  calc
    _ ≤ (K+1) * rebuild c d + rebuild c d + c * (K*d^2 + K*d^2 + d^2) := by gcongr
    _ = (K+2) * rebuild c d + (2*K+1) * (c*d^2) := by ring
    _ ≤ (K+2) * rebuild c d + (2*K+1) * rebuild c d := by
      have := le_mul_of_one_le_right (show 0 ≤ c*d^2 by positivity) hd1
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left this (by positivity))
    _ = (3*K+3) * rebuild c d := by ring
    _ ≤ (10*(K+1)) * rebuild c d := mul_le_mul_of_nonneg_right (by linarith) hw
    _ = _ := by unfold coeff rebuild; ring

theorem updateCost_nonneg {C d r : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    0 ≤ updateCost C d r := by
  unfold updateCost tiles rebuild
  split_ifs <;> positivity

theorem wide_le {C d m n : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ d) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h : ¬(m ≤ d ∧ n ≤ d)) :
    rebuild C d ≤ C*d^2 + updateCost C d m + updateCost C d n := by
  have h₀ : 0 ≤ C*d^2 := by positivity
  by_cases hmd : m ≤ d
  · have hnd := not_le.mp (fun hn' => h ⟨hmd, hn'⟩)
    rw [show updateCost C d n = rebuild C d by
      rw [updateCost, if_neg (hd.trans_lt hnd).ne', if_neg (not_le.mpr hnd)]]
    exact le_add_of_nonneg_left (add_nonneg h₀ (updateCost_nonneg hc hd hm))
  · rw [show updateCost C d m = rebuild C d by
      rw [updateCost, if_neg (hd.trans_lt (not_le.mp hmd)).ne', if_neg hmd]]
    exact (le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right (updateCost_nonneg hc hd hn))

namespace Trace
variable {D : ℝ} (T : Trace D) {d : Type*} [Fintype d] [DecidableEq d]
variable (A : Matrix d d ℝ) (B : ℕ → d → ℝ) (c : ℝ) (hd : 0 < Fintype.card d)

def direct (I : Finset ℕ) (u : ℕ → ℝ) : Block.Charged (Matrix d d ℝ) :=
  let U := Woodbury.batch (rows B I) (weights I u)
  let G := Block.product c hd U Uᵀ
  let P := Block.invert c (A + G.value)
  let n : ℝ := Fintype.card d
  let m : ℝ := I.card
  ⟨P.value, G.work + P.work + c * (m + n*m + n^2)⟩

theorem direct_value (I : Finset ℕ) (u : ℕ → ℝ) :
    (direct A B c hd I u).value = (gram A B I u)⁻¹ := by
  simp only [direct, Block.product_value, Block.invert]
  rw [Woodbury.batch_gram _ _ (weights_nonneg _ _)]
  rfl

theorem direct_work {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (I : Finset ℕ) (u : ℕ → ℝ)
    (hrows : (I.card : ℝ) ≤ K * Fintype.card d) :
    (direct A B c hd I u).work ≤ rebuild (coeff c K) (Fintype.card d) := by
  simp only [direct, Block.product_work, Block.invert, Fintype.card_coe]
  exact direct_le hc hK (by exact_mod_cast hd) (by positivity) hrows

/-- The exact two-batch computation, or a fresh rebuild for a wide batch. -/
def advance (r j t : ℕ) (P : Matrix d d ℝ) : Block.Charged (Matrix d d ℝ) :=
  if (T.oldRows r j t).card ≤ Fintype.card d ∧ (T.newRows r j t).card ≤ Fintype.card d then
    let X := Block.update c true P (T.obsolete B r j t)
    let Y := Block.update c false X.value (T.fresh B r j t)
    ⟨Y.value, entryCost c (Fintype.card d) (T.oldRows r j t).card (T.newRows r j t).card +
      X.work + Y.work⟩
  else direct A B c hd (T.active t) (T.estimate (r+1) j t)

theorem advance_value {A : Matrix d d ℝ} (hA : Woodbury.Positive A) (r j t : ℕ) :
    (T.advance A B c hd r j t (T.snapshot A B r (j+1) (parent t (2^j)))⁻¹).value =
      (T.snapshot A B (r+1) j t)⁻¹ := by
  unfold advance
  split
  · simp only [Block.update_value, Bool.false_eq_true, if_false, if_true]
    exact T.replace_snapshot B hA r j t
  · exact direct_value _ _ _ _ _ _

theorem advance_work {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (r j t : ℕ)
    (hrows : ((T.active t).card : ℝ) ≤ K * Fintype.card d) (P : Matrix d d ℝ) :
    (T.advance A B c hd r j t P).work ≤
      (2:ℝ)^j * quota j (batch (30 * coeff c K) (Fintype.card d) (T.job r j t) j) := by
  have hC : 0 ≤ coeff c K := by unfold coeff; positivity
  have h₂ : 2*c ≤ coeff c K := by linarith [coeff_lower hc hK]
  refine le_trans ?_ (T.sufficient hC (Nat.cast_nonneg _) _ _ _)
  rw [← T.oldRows_card, ← T.newRows_card]
  unfold advance
  split
  · rename_i h
    have hm : Fintype.card ↥(T.oldRows r j t) ≤ Fintype.card d := by simpa using h.1
    have hn : Fintype.card ↥(T.newRows r j t) ≤ Fintype.card d := by simpa using h.2
    have hx := Block.update_bound hc h₂ true P (T.obsolete B r j t) hm
    have hy := Block.update_bound hc h₂ false
      (Block.update c true P (T.obsolete B r j t)).value (T.fresh B r j t) hn
    simp only [Fintype.card_coe] at hx hy
    exact add_le_add (add_le_add
      (entryCost_le hc hK (by exact_mod_cast hd) (by positivity) (by exact_mod_cast h.1)
        (by positivity) (by exact_mod_cast h.2)) hx) hy
  · rename_i h
    exact (direct_work A B hd hc hK _ _ hrows).trans
      (wide_le hC (by positivity) (by positivity) (by positivity) (by exact_mod_cast h))

/-- The recursion specifies dependencies on completed records. It does
not charge the work of the same parent to its children. The time-zero
record is the supplied initial inverse. -/
def record : ℕ → ℕ → ℕ → Block.Charged (Matrix d d ℝ)
  | 0, _, t => if t = 0 then ⟨A⁻¹, 0⟩ else direct A B c hd (T.active t) (T.u t)
  | r+1, j, t => if t = 0 then ⟨A⁻¹, 0⟩ else
      T.advance A B c hd r j t (record r (j+1) (parent t (2^j))).value

theorem record_value {A : Matrix d d ℝ} (hA : Woodbury.Positive A) (r j t : ℕ) :
    (T.record A B c hd r j t).value = (T.snapshot A B r j t)⁻¹ := by
  induction r generalizing j t with
  | zero =>
    rw [record]
    split
    · subst t; rw [T.snapshot_zero]
    · rw [direct_value, snapshot, show T.estimate 0 j t = T.u t by funext i; rw [estimate]]
  | succ r ih =>
    rw [record]
    split
    · subst t; rw [T.snapshot_zero]
    · rw [ih, T.advance_value _ _ _ hA]

theorem record_solve {A : Matrix d d ℝ} (hA : Woodbury.Positive A)
    (r j t : ℕ) (y : d → ℝ) :
    T.snapshot A B r j t *ᵥ ((T.record A B c hd r j t).value *ᵥ y) = y := by
  rw [T.record_value _ _ _ hA]
  exact (gram_pos B hA _ _).solve _

/-- The scheduled inverse proposition in the block model. The finest job
has period one and provides the current approximate solve. Each positive
parent finishes by its child's launch time. The aggregate quota bound is
pointwise in the slot and includes simultaneous launches at all levels. -/
theorem inverse_schedule {A : Matrix d d ℝ} (hA : Woodbury.Positive A)
    {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hrows : ∀ t, ((T.active t).card : ℝ) ≤ K * Fintype.card d) :
    let C := 30 * coeff c K
    let n : ℝ := Fintype.card d
    ∃ J : ℕ, (Real.sqrt n ≤ (2:ℝ)^J ∧ (2:ℝ)^J < 2 * Real.sqrt n) ∧
      (∀ t, (T.record A B c hd J 0 t).value = (T.snapshot A B J 0 t)⁻¹) ∧
      (∀ t (x : d → ℝ),
        (x ⬝ᵥ gram A B (T.active t) (T.u t) *ᵥ x) / 2 ≤ x ⬝ᵥ T.snapshot A B J 0 t *ᵥ x ∧
        x ⬝ᵥ T.snapshot A B J 0 t *ᵥ x ≤ 2 * (x ⬝ᵥ gram A B (T.active t) (T.u t) *ᵥ x)) ∧
      (∀ j < J, ∀ t, (parent t (2^j) = 0 ∨ parent t (2^j) + 2*2^j ≤ t) ∧
        (T.record A B c hd (J-j) j t).work ≤
          (2:ℝ)^j * quota j (batch C n (T.job (J-(j+1)) j t) j)) ∧
      (∀ t, (T.record A B c hd 0 J t).work ≤ (2:ℝ)^J * quota J (rebuild C n)) ∧
      (∀ u, (∑ j ∈ range J, quota j (batch C n (T.job (J-(j+1)) j (start u (2^j))) j)) +
          quota J (rebuild C n) + (J+1 : ℝ) * (C*n) ≤ constant C D * n^2) := by
  have hC : 0 ≤ coeff c K := by unfold coeff; positivity
  obtain ⟨J,hJ,_,_,hr,hb⟩ := T.scheduled_maintenance hC
    (show 1 ≤ (Fintype.card d : ℝ) by exact_mod_cast hd)
  refine ⟨J, hJ, T.record_value B c hd hA J 0, T.snapshot_bound B hA J, ?_, ?_, hb⟩
  · intro j hj t
    refine ⟨(parent_spec t (2^j) (by positivity)).2.1, ?_⟩
    rw [show J-j = J-(j+1)+1 by omega, record]
    split
    · change (0:ℝ) ≤ _
      unfold quota
      positivity
    · exact T.advance_work A B hd hc hK _ _ _ (hrows t) _
  · intro t
    rw [record]
    split
    · change (0:ℝ) ≤ _
      unfold quota
      positivity
    · refine (direct_work A B hd hc hK _ _ (hrows t)).trans (le_trans ?_ hr)
      unfold rebuild
      have : coeff c K ≤ 30 * coeff c K := by linarith
      gcongr

end Trace
end Feasibility.Schedule
