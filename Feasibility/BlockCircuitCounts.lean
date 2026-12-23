import Feasibility.BlockPolynomial

/-!
# Budget for multiplicity certificates and evaluation wires

A finite sign and multiplicity code for every gate is included both in
the label and in the shared description. Each guard needs one auxiliary
coordinate. All increases are absorbed into a constant of the library.
-/
noncomputable section
namespace Feasibility.BlockWitness
open Cube

variable {d r h p g a M B L q m D C₀ : ℕ} {ℓ : ℝ}

def codeBound (C₀ : ℕ) := C₀ * (C₀ * (2 * 3^C₀))
def circuitBudget (C₀ : ℕ) :=
  C₀ * codeBound C₀ ^ (2*C₀) + 32 * (C₀+1)^2

theorem circuitBudget_pos (C₀ : ℕ) : 0 < circuitBudget C₀ := by
  unfold circuitBudget
  positivity

theorem circuitBudget_ge (C₀ : ℕ) : 32 * (C₀+1)^2 ≤ circuitBudget C₀ :=
  Nat.le_add_left _ _

theorem circuitBudget_le (C₀ : ℕ) : C₀ ≤ circuitBudget C₀ :=
  le_trans (by nlinarith) (circuitBudget_ge C₀)

theorem codes_bounded (hm : m ≤ C₀) (hD : D ≤ C₀) (hC : 0 < C₀)
    {N : ℕ} (hg : g ≤ 2*C₀*N) :
    Fintype.card (Fin g → Gate.Code m D) ≤ (codeBound C₀ ^ (2*C₀)) ^ N := by
  rw [Fintype.card_fun, Fintype.card_fin, Gate.code_card, ← pow_mul]
  have hpos : 0 < codeBound C₀ := by unfold codeBound; positivity
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul hm (Nat.mul_le_mul hD
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 3) hm)))) _).trans
      (Nat.pow_le_pow_right hpos hg)

theorem label_budget (hC : 0 < C₀) (hm : m ≤ C₀) (hD : D ≤ C₀)
    (hq : 1 ≤ q) (hg : g ≤ C₀*d*(q+1)) (hL : L ≤ Fintype.card (Pattern d q C₀ ℓ)) :
    L * Fintype.card (Fin g → Gate.Code m D) ≤
      Fintype.card (Pattern d q (circuitBudget C₀) ℓ) := by
  have hg' : g ≤ 2*C₀*(d*q) :=
    hg.trans ((Nat.mul_le_mul_left (C₀*d) (show q+1 ≤ 2*q by omega)).trans_eq (by ring))
  have hh := Nat.mul_le_mul hL (codes_bounded hm hD hC hg')
  rw [pattern_card,mul_right_comm,← mul_pow] at hh
  rw [pattern_card]
  exact hh.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (circuitBudget_le _)) _))

theorem description_budget (hd : 0 < d) (hC : 0 < C₀) (hm : m ≤ C₀) (hD : D ≤ C₀)
    (hq : q ≤ d) (hg : g ≤ C₀*d*(q+1)) (hB : B ≤ Fintype.card (Description d C₀)) :
    B * Fintype.card (Fin g → Gate.Code m D) ≤
      Fintype.card (Description d (circuitBudget C₀)) := by
  have hg' : g ≤ 2*C₀*(C₀*d^2) := by
    calc
      _ ≤ C₀*d*(2*d) := hg.trans (Nat.mul_le_mul_left _ (by omega))
      _ = 2*C₀*d^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hC)
  have hh := Nat.mul_le_mul hB (codes_bounded hm hD hC hg')
  rw [description_card,mul_assoc,← mul_pow,mul_right_comm C₀] at hh
  rw [description_card]
  have hc := circuitBudget_le C₀
  have hn := Nat.mul_le_mul_right (d^2) hc
  have hc' := circuitBudget_pos C₀
  have hbase : C₀ * codeBound C₀ ^ (2*C₀) * (C₀*d^2)^C₀ ≤
      circuitBudget C₀ * (circuitBudget C₀*d^2)^(circuitBudget C₀) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) ((Nat.pow_le_pow_left hn _).trans
      (Nat.pow_le_pow_right (by positivity) hc))
  exact hh.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (by positivity) hn)))

theorem variable_budget (hr : d=2*r) (hp : p=r+g) (ha : a=g*(m+1)+M+1)
    (hd : 0 < d) (hm : m ≤ C₀)
    (hh : h ≤ C₀*d*(q+1)) (hM : M ≤ C₀*d*(q+1)) (hg : g ≤ C₀*d*(q+1)) :
    System.varCount d r h (p+(a+1)) (g+(a+1)) ≤ circuitBudget C₀*d^2*(q+1) := by
  simp only [System.varCount, InCoord, Visible, Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  let A := (C₀+1)^2
  let t := d*(q+1)
  have hc : C₀ ≤ A := by unfold A; nlinarith
  have hac : 0 < A := by unfold A; positivity
  have ht : 0 < t := by unfold t; positivity
  have hrd : r ≤ d := by omega
  have hdt : d ≤ A*t := (Nat.le_mul_of_pos_right d (Nat.succ_pos q)).trans
    (Nat.le_mul_of_pos_left _ hac)
  have hg' : g ≤ A*t := hg.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_right _ hc)
  have hh' : h ≤ A*t := hh.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_right _ hc)
  have ha' : a ≤ A*t := by
    have h₁ := Nat.mul_le_mul hg (Nat.succ_le_succ hm)
    have h₂ : 1 ≤ d*(q+1) := ht
    unfold A t
    linarith only [ha,hM,h₁,h₂]
  have hs : r * (p+(a+1)+(g+(a+1))) ≤ d*(7*(A*t)) :=
    Nat.mul_le_mul hrd (by omega)
  have hn : circuitBudget C₀*d^2*(q+1) ≥ 32*(A*t)*d := by
    have h := Nat.mul_le_mul_right (q+1) (Nat.mul_le_mul_right (d^2) (circuitBudget_ge C₀))
    unfold A t
    linarith only [h]
  have h₁ := Nat.mul_le_mul_left d hdt
  have h₂ := Nat.mul_le_mul hrd hrd
  have h₃ := Nat.mul_le_mul_left d hrd
  have h₄ := Nat.le_mul_of_pos_left (A*t) hd
  linarith only [hn,hs,h₁,h₂,h₃,h₄,hdt,hrd,hh',show 0 ≤ A*t*d by positivity]


/-- The constant depends only on the original bounds for the gate library
and the path encoding. In particular it is independent of the precision. -/
theorem circuitBounds
    (s : System d (r+1) h (p+(a+1)) (g+(a+1))
      (B * Fintype.card (Fin g → Gate.Code m D)) (2*D+4))
    (hr : d=2*(r+1)) (hp : p=(r+1)+g) (ha : a=g*(m+1)+M+1) (hd : 0<d)
    (hq : q≤d) (hq' : 1≤q) (hC : 0<C₀) (hm : m≤C₀) (hD : D≤C₀)
    (hh : h≤C₀*d*(q+1)) (hM : M≤C₀*d*(q+1)) (hg : g≤C₀*d*(q+1))
    (hL : 0<L ∧ L≤Fintype.card (Pattern d q C₀ ℓ))
    (hB : 0<B ∧ B≤Fintype.card (Description d C₀)) (hD' : 0<D) (hm' : 0<m) :
    Bounds s (circuitBudget C₀) (L*Fintype.card (Fin g → Gate.Code m D)) q ℓ := by
  have hk : 0 < Fintype.card (Fin g → Gate.Code m D) := by
    rw [Fintype.card_fun, Fintype.card_fin, Gate.code_card]
    positivity
  refine ⟨Nat.mul_pos hL.1 hk,label_budget hC hm hD hq' hg hL.2,?_,Nat.mul_pos hB.1 hk,
    description_budget hd hC hm hD hq hg hB.2,variable_budget hr hp ha hd hm hh hM hg,?_⟩
  · rw [mul_assoc] at hh
    exact hh.trans (Nat.mul_le_mul (circuitBudget_le _) (by nlinarith))
  · exact le_trans (by nlinarith) (circuitBudget_ge C₀)

open Survivors in
theorem circuit_calls {n d : ℕ} {A ℓ : ℝ} (hA : 1 ≤ A) (hn : cutoff A ≤ n)
    (hl : (n:ℝ) ≤ ℓ) (hnd : n ≤ 4*d) (hdn : d ≤ n) :
    1 ≤ calls d ℓ (rate A) ∧ calls d ℓ (rate A) ≤ d := by
  have hdl := (Nat.cast_le (α := ℝ) |>.mpr hdn).trans hl
  refine ⟨?_,call_dim hdl hA⟩
  rw [calls,min_eq_left hdl]
  apply Nat.le_floor
  push_cast
  have h := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 4*d by exact_mod_cast hnd) (rate_pos hA).le
  linarith only [h,rate_size hA hn]

end Feasibility.BlockWitness
