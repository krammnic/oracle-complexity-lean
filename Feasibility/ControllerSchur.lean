import Feasibility.CostBlocks
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Reducing positive definite inversion to six half-size products -/
noncomputable section
namespace Feasibility.Schedule.Schur
open Matrix
open scoped Matrix ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {C : Matrix n m ℝ} {D : Matrix n n ℝ}

omit [DecidableEq m] [DecidableEq n] in
theorem first (h : (fromBlocks A B C D).PosDef) : A.PosDef := by
  refine ⟨h.1.submatrix Sum.inl, ?_⟩
  intro x hx
  have hv := h.2 (Sum.elim x (0 : n → ℝ)) (fun he => hx (funext fun i => congrFun he (.inl i)))
  rw [star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim] at hv
  rw [star_trivial]
  change 0 < x ⬝ᵥ (A *ᵥ x + B *ᵥ 0) + (0 : n → ℝ) ⬝ᵥ _ at hv
  simpa using hv

omit [DecidableEq m] [DecidableEq n] in
theorem second (h : (fromBlocks A B C D).PosDef) : D.PosDef := by
  refine ⟨h.1.submatrix Sum.inr, ?_⟩
  intro x hx
  have hv := h.2 (Sum.elim (0 : m → ℝ) x) (fun he => hx (funext fun i => congrFun he (.inr i)))
  rw [star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim] at hv
  rw [star_trivial]
  change 0 < (0 : m → ℝ) ⬝ᵥ _ + x ⬝ᵥ (C *ᵥ 0 + D *ᵥ x) at hv
  simpa using hv

/-- X is the inverse of A, Y the inverse of D-(CX)B. Compute
R=CX, L=XB, P=LY and Q=YR, then the correction PR. -/
def combine (X : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (Y : Matrix n n ℝ) :=
  let R := C * X
  let L := X * B
  let P := L * Y
  let Q := Y * R
  fromBlocks (X + P * R) (-P) (-Q) Y

theorem split (h : (fromBlocks A B C D).PosDef) :
    A.PosDef ∧ (D - C * A⁻¹ * B).PosDef ∧
    combine A⁻¹ B C (D - C * A⁻¹ * B)⁻¹ = (fromBlocks A B C D)⁻¹ := by
  letI := (first h).isUnit.invertible
  letI := h.isUnit.invertible
  letI := invertibleOfFromBlocks₁₁Invertible A B C D
  have he := invOf_fromBlocks₁₁_eq A B C D
  simp only [invOf_eq_nonsing_inv] at he
  have hx := h.inv
  rw [he] at hx
  refine ⟨first h, posDef_inv_iff.mp (second hx), ?_⟩
  rw [he]
  simp only [combine, Matrix.mul_assoc]

end Feasibility.Schedule.Schur

namespace Feasibility.Schedule.Schur
open Matrix
open scoped Matrix ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m m ℝ}

theorem reindex_pos (h : A.PosDef) (e : n ≃ m) :
    (A.submatrix e e).PosDef := by
  refine ⟨h.1.submatrix _, ?_⟩
  intro x hx
  have hh := h.2 (x ∘ e.symm) (by
    intro he
    apply hx
    funext i
    simpa using congrFun he (e i))
  rw [star_trivial, submatrix_mulVec_equiv]
  rw [star_trivial] at hh
  exact hh.trans_eq (dotProduct_comp_equiv_symm x (A *ᵥ (x ∘ e.symm)) e.symm).symm

def cut (d : Type) [Fintype d] (k : ℕ) :
    (Fin (min (Fintype.card d) (2^k)) ⊕ Fin (Fintype.card d - 2^k)) ≃ d :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)

/-- The only scalar division is at a leaf. Empty sides cause no difficulty. -/
def invert : ℕ → {d : Type} → [Fintype d] → [DecidableEq d] →
    Matrix d d ℝ → Matrix d d ℝ
  | 0, _, _, _, X => diagonal fun i => (X i i)⁻¹
  | k+1, d, _, _, X =>
    let e := cut d k
    let Y := X.submatrix e e
    let P := invert k Y.toBlocks₁₁
    let R := Y.toBlocks₂₁ * P
    let Q := invert k (Y.toBlocks₂₂ - R * Y.toBlocks₁₂)
    let L := P * Y.toBlocks₁₂
    let H := L * Q
    (fromBlocks (P + H * R) (-H) (-(Q * R)) Q).submatrix e.symm e.symm

theorem invert_eq (k : ℕ) {d : Type} [Fintype d] [DecidableEq d]
    (X : Matrix d d ℝ) (h : X.PosDef) (hd : Fintype.card d ≤ 2^k) :
    invert k X = X⁻¹ := by
  induction k generalizing d with
  | zero =>
    haveI : Subsingleton d := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hd)
    simp only [invert, inv_subsingleton, Ring.inverse_eq_inv]
  | succ k ih =>
    let e := cut d k
    let Y := X.submatrix e e
    have hy : (fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂).PosDef := by
      rw [fromBlocks_toBlocks]
      exact reindex_pos h e
    obtain ⟨ha,hs,he⟩ := split hy
    rw [fromBlocks_toBlocks] at he
    rw [pow_succ] at hd
    have h1 := ih _ ha (by rw [Fintype.card_fin]; omega)
    have h2 := ih _ hs (by rw [Fintype.card_fin]; omega)
    rw [invert]
    change (combine (invert k Y.toBlocks₁₁) Y.toBlocks₁₂ Y.toBlocks₂₁
      (invert k (Y.toBlocks₂₂ - Y.toBlocks₂₁ * invert k Y.toBlocks₁₁ * Y.toBlocks₁₂))).submatrix
        e.symm e.symm = _
    rw [h1,h2,he]
    simp [Y]

end Feasibility.Schedule.Schur

namespace Feasibility.Schedule.Schur

/-- One division at a leaf. At an internal node we pay for two recursive
calls, six products (sharing CX), and sixteen block-sized arrays of
entrywise work for copies, signs, addition and subtraction. -/
def work (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 2 * work c k + 6 * rebuild c ((2:ℝ)^k) + 16 * ((2:ℝ)^k)^2

theorem work_le {c : ℝ} (hc : 1 ≤ c) (k : ℕ) :
    work c k ≤ 12 * rebuild c ((2:ℝ)^k) := by
  induction k with
  | zero => simp only [work, rebuild, pow_zero, one_pow, Real.one_rpow, mul_one]; linarith
  | succ k ih =>
    let s := (2:ℝ)^k
    have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
    have h : s^2 ≤ rebuild c s := by
      exact (le_mul_of_one_le_left (sq_nonneg _) hc).trans (le_mul_of_one_le_right
        (mul_nonneg (by linarith) (sq_nonneg _)) (Real.one_le_rpow hs (by norm_num)))
    have hg : 4 * rebuild c s ≤ rebuild c (s*2) := by
      have hp : s^((2:ℝ)/5) ≤ (s*2)^((2:ℝ)/5) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      unfold rebuild
      linarith only [mul_le_mul_of_nonneg_left hp
        (show 0 ≤ c*s^2 by exact mul_nonneg (by linarith) (sq_nonneg _))]
    rw [work,pow_succ]
    change 2 * work c k + 6 * rebuild c s + 16 * s^2 ≤ 12 * rebuild c (s * 2)
    change work c k ≤ 12 * rebuild c s at ih
    linarith only [h,hg,ih,sq_nonneg s]

theorem rounded {c d s : ℝ} (hc : 1 ≤ c) (hd : 1 ≤ d) (hs : 0 ≤ s) (h : s ≤ 2*d) :
    rebuild c s ≤ 8 * rebuild c d := by
  have hp : 0 ≤ c := by linarith
  have h0 : 0 ≤ d := by linarith
  have hr : s^((2:ℝ)/5) ≤ 2 * d^((2:ℝ)/5) := by
    refine (Real.rpow_le_rpow hs h (by norm_num : (0:ℝ) ≤ 2/5)).trans ?_
    rw [Real.mul_rpow (by norm_num) h0]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (2:ℝ)/5 ≤ 1)).trans_eq (Real.rpow_one _))
      (by positivity)
  unfold rebuild
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h 2) hp)
    hr (by positivity) (by positivity)).trans_eq ?_
  ring

theorem reduction {d : Type} [Fintype d] [DecidableEq d] (hd : 0 < Fintype.card d)
    {c : ℝ} (hc : 1 ≤ c) :
    ∃ k, (∀ X : Matrix d d ℝ, X.PosDef → invert k X = X⁻¹) ∧
      work c k ≤ rebuild (96*c) (Fintype.card d) := by
  have h : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
  obtain ⟨k,lo,hi⟩ := Trace.level_exists (one_le_pow₀ h (n := 2))
  rw [Real.sqrt_sq (Nat.cast_nonneg _)] at lo hi
  refine ⟨k, fun X hx => invert_eq k X hx (by exact_mod_cast lo), ?_⟩
  refine (work_le hc k).trans ((mul_le_mul_of_nonneg_left
    (rounded hc h (by positivity) hi.le) (by norm_num : (0:ℝ) ≤ 12)).trans_eq ?_)
  unfold rebuild
  ring

end Feasibility.Schedule.Schur
