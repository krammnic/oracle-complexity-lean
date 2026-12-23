import Feasibility.CostCenter
import Feasibility.EditOrder

/-!
# Maintaining the reference inverse and all its scores

One distinguished scaled row can be inserted or deleted. A correction is
a deletion followed by an insertion, even if the new scale is smaller.
The other rows' scores use one common matrix-vector product. The score
vector and inverse can be carried through arbitrary reorderings.
-/

noncomputable section
namespace Feasibility.Edits.Bank
open Matrix Determinant Progress Endpoint Schedule.Block
open scoped Matrix

variable {d ι κ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]

structure Data (d ι : Type*) where
  inv : Matrix d d ℝ
  scores : ι → ℝ

def data (l : d → ℝ) (B : Matrix ι d ℝ) : Data d ι :=
  ⟨(gram l B)⁻¹, score l B⟩

def permute (e : κ ≃ ι) (X : Data d ι) : Data d κ := ⟨X.inv, X.scores ∘ e⟩

theorem permute_value (e : κ ≃ ι) (l : d → ℝ) (B : Matrix ι d ℝ) :
    permute e (data l B) = data l (reRows e B) := by
  simp only [permute, data, reGram, Data.mk.injEq, true_and]
  exact funext fun i => (reScore e B l i).symm

def column (b : d → ℝ) : Matrix d Unit ℝ := Matrix.of fun i _ => b i

omit [Fintype d] [DecidableEq d] in
theorem column_gram (b : d → ℝ) : column b * (column b)ᵀ = vecMulVec b b := by
  ext i j
  simp [column, Matrix.mul_apply, vecMulVec_apply]

/-- A common vector v serves all retained rows. The scalar q also
determines the newly inserted score. -/
def changes (B : Matrix ι d ℝ) (b : d → ℝ) (P : Matrix d d ℝ) :=
  let v := P *ᵥ b
  let q := b ⬝ᵥ v
  let y := B *ᵥ v
  (fun i => (y i)^2 / (1+q), frac q)

/-- The two matrix-vector products, a dot product, score arithmetic
and the entrywise rank-one work, separate from block multiplications. -/
def extra (c d m : ℝ) :=
  Schedule.entryCost c d 0 1 + 2*d^2 + 2*d + 2*m*d + 4*m + 4

def push (c : ℝ) (B : Matrix ι d ℝ) (b : d → ℝ) (X : Data d ι) : Charged (Data d (ι ⊕ Unit)) :=
  let Y := update c false X.inv (column b)
  let z := changes B b X.inv
  ⟨⟨Y.value, extend (X.scores - z.1) z.2⟩, Y.work + extra c (Fintype.card d) (Fintype.card ι)⟩

def pop (c : ℝ) (B : Matrix ι d ℝ) (b : d → ℝ) (X : Data d (ι ⊕ Unit)) : Charged (Data d ι) :=
  let Y := update c true X.inv (column b)
  let z := changes B b Y.value
  ⟨⟨Y.value, fun i => X.scores (.inl i) + z.1 i⟩,
    Y.work + extra c (Fintype.card d) (Fintype.card ι)⟩

def correct (c : ℝ) (B : Matrix ι d ℝ) (b b' : d → ℝ) (X : Data d (ι ⊕ Unit)) :=
  let Y := pop c B b X
  let Z := push c B b' Y.value
  Charged.mk Z.value (Y.work + Z.work)

variable {l : d → ℝ}
theorem push_value (hl : ∀ j, 0 < l j) (c : ℝ) (B : Matrix ι d ℝ) (b : d → ℝ) :
    (push c B b (data l B)).value = data l (attach B b) := by
  have h : Woodbury.Positive (gram l B) := by
    intro x hx
    have hp := (gram_pos hl B).2 x hx
    rwa [star_trivial] at hp
  simp only [push, data, update_value, Bool.false_eq_true, if_false, Data.mk.injEq]
  constructor
  · rw [gram_attach, ← column_gram, Woodbury.insert_batch h]
    rfl
  · funext i
    cases i with
    | inl i => exact (old_score hl B b i).symm
    | inr i => exact (new_score hl B b).symm

theorem pop_value (hl : ∀ j, 0 < l j) (c : ℝ) (B : Matrix ι d ℝ) (b : d → ℝ) :
    (pop c B b (data l (attach B b))).value = data l B := by
  have hp : Woodbury.Positive (gram l B) := by
    intro x hx
    have h := (gram_pos hl B).2 x hx
    rwa [star_trivial] at h
  have hret : Woodbury.Positive (gram l (attach B b) - column b * (column b)ᵀ) := by
    rwa [gram_attach, column_gram, add_sub_cancel_right]
  have he := Woodbury.remove_batch (column b) hret
  rw [show gram l (attach B b) - column b * (column b)ᵀ = gram l B by
    rw [gram_attach, column_gram, add_sub_cancel_right]] at he
  have hy : Woodbury.dropInverse (gram l (attach B b))⁻¹ (column b) = (gram l B)⁻¹ := he.symm
  simp only [pop, data, update_value, if_true, hy, Data.mk.injEq, true_and]
  funext i
  rw [old_score hl]
  exact sub_add_cancel _ _

theorem correct_value (hl : ∀ j, 0 < l j) (c : ℝ) (B : Matrix ι d ℝ) (b b' : d → ℝ) :
    (correct c B b b' (data l (attach B b))).value = data l (attach B b') := by
  simp only [correct, pop_value hl, push_value hl]

omit [DecidableEq d] in
theorem rank_work {c : ℝ} (hc : 0 ≤ c) (hd : 0 < Fintype.card d)
    (del : Bool) (P : Matrix d d ℝ) (b : d → ℝ) :
    (update c del P (column b)).work ≤ 30*c * (Fintype.card d : ℝ)^2 := by
  have h := update_bound hc (show 2*c ≤ 2*c by rfl) del P (column b) (by simpa using hd)
  simp only [Fintype.card_unit, Nat.cast_one] at h
  have h' := Schedule.updateCost_le (show 0 ≤ 2*c by positivity)
    (Nat.cast_nonneg (Fintype.card d)) (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ 1 by rfl)
  rw [Real.one_rpow, mul_one] at h'
  linarith only [h,h']

def budget (c K : ℝ) := 40*c + 10 + 6*K

theorem extra_le {c K d m : ℝ} (hc : 0 ≤ c) (hd : 1 ≤ d)
    (hK : 0 ≤ K) (hm : m ≤ K*d) :
    30*c*d^2 + extra c d m ≤ budget c K * d^2 := by
  have he := Schedule.entryCost_le hc (show (0:ℝ) ≤ 0 by norm_num) hd le_rfl (by positivity)
    zero_le_one hd
  unfold Schedule.coeff at he
  have hd' : d ≤ d^2 := by nlinarith
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hd' hK)
  have hmd := mul_le_mul_of_nonneg_right hm (show 0 ≤ d by linarith)
  unfold extra budget
  linarith only [hd,hd',hm',hmd,he]

variable {c K : ℝ}

omit [DecidableEq d] in
theorem push_work (hc : 0 ≤ c) (hd : 0 < Fintype.card d) (hK : 0 ≤ K)
    (hm : (Fintype.card ι : ℝ) ≤ K * Fintype.card d)
    (B : Matrix ι d ℝ) (b : d → ℝ) (X : Data d ι) :
    (push c B b X).work ≤ budget c K * (Fintype.card d : ℝ)^2 :=
  (add_le_add (rank_work hc hd false X.inv b) le_rfl).trans
    (extra_le hc (by exact_mod_cast hd) hK hm)

omit [DecidableEq d] in
theorem pop_work (hc : 0 ≤ c) (hd : 0 < Fintype.card d) (hK : 0 ≤ K)
    (hm : (Fintype.card ι : ℝ) ≤ K * Fintype.card d)
    (B : Matrix ι d ℝ) (b : d → ℝ) (X : Data d (ι ⊕ Unit)) :
    (pop c B b X).work ≤ budget c K * (Fintype.card d : ℝ)^2 :=
  (add_le_add (rank_work hc hd true X.inv b) le_rfl).trans
    (extra_le hc (by exact_mod_cast hd) hK hm)

omit [DecidableEq d] in
theorem correct_work (hc : 0 ≤ c) (hd : 0 < Fintype.card d) (hK : 0 ≤ K)
    (hm : (Fintype.card ι : ℝ) ≤ K * Fintype.card d)
    (B : Matrix ι d ℝ) (b b' : d → ℝ) (X : Data d (ι ⊕ Unit)) :
    (correct c B b b' X).work ≤ 2 * budget c K * (Fintype.card d : ℝ)^2 := by
  rw [mul_assoc, two_mul]
  exact add_le_add (pop_work hc hd hK hm B b X) (push_work hc hd hK hm B b' _)

/-- The priority scan needs no logarithm. Exponentiation is strictly
increasing, and the cutoff becomes the rational number 101/100. -/
theorem error_key {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.exp |err x y| = max (x/y) (y/x) := by
  have h : Monotone Real.exp := fun _ _ h => Real.exp_le_exp.mpr h
  rw [abs_eq_max_neg, h.map_max, err, neg_sub, Real.exp_sub, Real.exp_sub,
    Real.exp_log hx, Real.exp_log hy]

theorem correction_test {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    h₀ ≤ |err x y| ↔ 101/100 ≤ max (x/y) (y/x) := by
  rw [← Real.exp_le_exp, error_key hx hy, h₀, Real.exp_log (by norm_num)]

end Feasibility.Edits.Bank
