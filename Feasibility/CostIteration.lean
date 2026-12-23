import Feasibility.CostReference

/-!
# One slot including the fixed-length inner loop

The inner iteration reads a table of reference scores and the already
computed cap-adjusted inverse. It does not evaluate an inverse or a score
from scratch. The cost model charges two scalar operations per entry in
a matrix-vector product and explicit bounds for scalar and coordinatewise
arithmetic. The oracle's own running time is excluded.
-/

noncomputable section
namespace Feasibility
open Matrix Determinant Endpoint Center
open scoped Matrix

namespace Arithmetic
open Schedule.Block

variable {d ι : Type*} [Fintype d] [Fintype ι]

def matvec (B : Matrix ι d ℝ) (v : d → ℝ) : Charged (ι → ℝ) :=
  ⟨B *ᵥ v, 2 * (Fintype.card ι : ℝ) * Fintype.card d⟩

/-- A single step. Store the vector of row slacks once, form the scaled
coefficients once, and use the raw rows for the transpose product. The
non-matrix work covers the cap dot product, cap coefficient, diagonal
ridge, affine and vector updates, and ten operations per active row. -/
def inner (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ)
    (σ : ι → ℝ) (P : Matrix d d ℝ) (v : d → ℝ) : Charged (d → ℝ) :=
  let D := matvec N v
  let s := S.s + D.value
  let h := S.h + S.z ⬝ᵥ v
  let b := fun i => Endpoint.coeff (σ i) (S.r i) (s i) / s i
  let R := matvec Nᵀ b
  let g := (fun j => l j * (S.X j + v j)) - ((1 + A/h)/h) • S.z + S.a - R.value
  let Z := matvec P g
  ⟨v - (1/8:ℝ) • Z.value,
    D.work + R.work + Z.work + 10 * (Fintype.card ι : ℝ) + 10 * Fintype.card d + 4⟩

def run (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ)
    (σ : ι → ℝ) (P : Matrix d d ℝ) : ℕ → Charged (d → ℝ)
  | 0 => ⟨0,0⟩
  | i+1 =>
    let X := run S l N A σ P i
    let Y := inner S l N A σ P X.value
    ⟨Y.value, X.work + Y.work⟩

theorem inner_work (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ)
    (σ : ι → ℝ) (P : Matrix d d ℝ) (v : d → ℝ) :
    let n : ℝ := Fintype.card d
    let m : ℝ := Fintype.card ι
    (inner S l N A σ P v).work = 2*n^2 + 4*n*m + 10*m + 10*n + 4 := by
  simp only [inner, matvec]
  ring

theorem run_work (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ)
    (σ : ι → ℝ) (P : Matrix d d ℝ) (i : ℕ) :
    let n : ℝ := Fintype.card d
    let m : ℝ := Fintype.card ι
    (run S l N A σ P i).work = i * (2*n^2 + 4*n*m + 10*m + 10*n + 4) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    simp only [run, inner_work, ih, Nat.cast_succ, add_mul, one_mul]

variable [DecidableEq d]

theorem inner_value (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ)
    (M : Matrix d d ℝ) (v : d → ℝ) :
    (inner S l N A (score l (slackRows N S.r)) M⁻¹ v).value =
      v - (1/8:ℝ) • (M⁻¹ *ᵥ gradAt S l N A v) := by
  have he : diagonal l *ᵥ (S.X + v) = (fun j => l j * (S.X j + v j)) := by
    funext j
    rw [mulVec_diagonal]
    rfl
  rw [gradAt, gradient, unscale, he]
  rfl

theorem run_value (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ)
    (M : Matrix d d ℝ) (i : ℕ) :
    (run S l N A (score l (slackRows N S.r)) M⁻¹ i).value = iter S l N A M i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [run, inner_value, ih, iter]

/-- An insertion shift can use the reference inverse already in the bank. -/
def shiftFrom (P : Matrix d d ℝ) (a : d → ℝ) :=
  Real.sqrt ((a ⬝ᵥ P *ᵥ a) / Progress.w)

theorem shiftFrom_value (l : d → ℝ) (B : Matrix ι d ℝ) (a : d → ℝ) :
    shiftFrom (Edits.Bank.data l B).inv a = Edits.shift (gram l B) a := rfl

/-- Remaining scalar and vector work. The priority scan allows one more
row before a deletion. The shift uses one dense product and one dot
product. Allowances also include updating the affine slope, scaling a
changed row, the cap, copying row data, and evaluating the final slacks.
The additive potential constant is used only in the proof. -/
def overhead (n m : ℝ) :=
  10*(m+1) + (2*n^2 + 2*n + 2) + (8*n + 20) + (2*n*m + m + 4*n + 2) + (2*n*m + 4*m)

theorem scalar_bounds {n m K : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K) (hm : m ≤ K*n) :
    overhead n m ≤ (50 + 20*K) * n^2 ∧
    2*n^2 + 4*n*m + 10*m + 10*n + 4 ≤ (16 + 14*K) * n^2 := by
  have hn' : n ≤ n^2 := by nlinarith
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hn' hK)
  have hmn := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ n)
  have hk := mul_nonneg hK (sq_nonneg n)
  unfold overhead
  constructor <;> linarith only [hn,hn',hm',hmn,hk]

end Arithmetic

namespace Schedule.Trace
open Arithmetic

variable {D : ℝ} (T : Trace D) {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable (B : ℕ → d → ℝ) (hd : 0 < Fintype.card d)

/-- The simultaneous per-level quotas and their identifier and weight setup. -/
def slot (J u : ℕ) (C n : ℝ) :=
  (∑ j ∈ Finset.range J, quota j (batch C n (T.job (J-(j+1)) j (start u (2^j))) j)) +
    quota J (rebuild C n) + (J+1 : ℝ) * (C*n)

/-- A single coefficient, independent of dimension and request history.
Two reference batches suffice for the most expensive edit. -/
def iterationConstant (c K D : ℝ) :=
  constant (30 * coeff c K) D + 2 * Edits.Bank.budget c K + (50 + 20*K) +
    40*c + steps * (16 + 14*K)

/-- The displacement computation uses a single cap solve and the fixed
number of steps from the recentering proof. -/
def recenter (J t : ℕ) (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ)
    (A c : ℝ) (σ : ι → ℝ) : Block.Charged (d → ℝ) :=
  let P := T.capSolve B J t l S.z (capK A S.h) c hd
  let Y := Arithmetic.run S l N A σ P.value steps
  ⟨Y.value, P.work + Y.work⟩

theorem recenter_value (J t : ℕ) (S : State d ι) {l : d → ℝ} (N : Matrix ι d ℝ)
    (A c : ℝ) (hl : ∀ j, 0 < l j) :
    (T.recenter B hd J t S l N A c (Edits.Bank.data l (slackRows N S.r)).scores).value =
      iter S l N A (T.capped B J t l S.z (capK A S.h)) steps := by
  simp only [recenter, Edits.Bank.data, T.capSolve_value B J t hl, run_value]

theorem recenter_work (J t : ℕ) (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ)
    (A : ℝ) (σ : ι → ℝ) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hm : (Fintype.card ι : ℝ) ≤ K * Fintype.card d) :
    (T.recenter B hd J t S l N A c σ).work ≤
      (40*c + steps * (16 + 14*K)) * (Fintype.card d : ℝ)^2 := by
  have h := (scalar_bounds (by exact_mod_cast hd) hK hm).2
  have hcap := T.capSolve_work B J t l S.z (capK A S.h) hc hd
  simp only [recenter, run_work]
  rw [add_mul, mul_assoc (steps:ℝ)]
  exact add_le_add hcap (mul_le_mul_of_nonneg_left h (by positivity))

/-- For every request consistent with the history, the available model
satisfies the hypotheses of the recentering proof and the charged run
returns exactly its displacement. The slot inequality covers simultaneous
background jobs, up to two reference edits (Bank.correct_work), the scalar
and vector allowance, the cap update and all inner steps. -/
theorem iteration_schedule (J : ℕ)
    (hlo : Real.sqrt (Fintype.card d) ≤ (2:ℝ)^J)
    (hhi : (2:ℝ)^J < 2 * Real.sqrt (Fintype.card d))
    (l : d → ℝ) (hl : ∀ j, 0 < l j) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hrows : ∀ t, ((T.active t).card : ℝ) ≤ K * Fintype.card d) :
    let n : ℝ := Fintype.card d
    let C := 30 * coeff c K
    (∀ j < J, ∀ t,
        (T.record (diagonal l) B c hd (J-j) j t).work ≤
          (2:ℝ)^j * quota j (batch C n (T.job (J-(j+1)) j t) j)) ∧
      (∀ t, (T.record (diagonal l) B c hd 0 J t).work ≤
        (2:ℝ)^J * quota J (rebuild C n)) ∧
      (∀ t {ι : Type} [Fintype ι] (S : State d ι) (N : Matrix ι d ℝ) (A : ℝ)
        (e : ι ≃ ↥(T.active t)), (∀ i, N i = B (e i).val) →
        (∀ i, T.u t (e i).val = -2 * Real.log (S.s i)) →
        0 ≤ A →
        Model (base S l N A) (T.capped B J t l S.z (capK A S.h)) ∧
        (T.recenter B hd J t S l N A c (Edits.Bank.data l (slackRows N S.r)).scores).value =
          iter S l N A (T.capped B J t l S.z (capK A S.h)) steps ∧
        T.slot J t C n + 2 * Edits.Bank.budget c K * n^2 + overhead n (Fintype.card ι) +
          (T.recenter B hd J t S l N A c (Edits.Bank.data l (slackRows N S.r)).scores).work ≤
            iterationConstant c K D * n^2) := by
  have hI := Woodbury.diagonal_positive hl
  obtain ⟨J',hJ',_,_,hw,htop,hslot⟩ := T.inverse_schedule B hd hI hc hK hrows
  have le (i j : ℕ) (h₁ : Real.sqrt (Fintype.card d) ≤ (2:ℝ)^j)
      (h₂ : (2:ℝ)^i < 2 * Real.sqrt (Fintype.card d)) : i ≤ j := by
    by_contra! h
    have h₃ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j+1 ≤ i from h)
    rw [pow_succ] at h₃
    linarith
  have eq := le_antisymm (le J' J hlo hJ'.2) (le J J' hJ'.1 hhi)
  subst J'
  refine ⟨fun j hj t => (hw j hj t).2, htop, ?_⟩
  intro t ι _ S N A e hN hs hA
  have hm : (Fintype.card ι : ℝ) ≤ K * Fintype.card d := by
    rw [Fintype.card_congr e, Fintype.card_coe]
    exact hrows t
  refine ⟨T.center_model B J t e hN hs hl hA, T.recenter_value B hd J t S N A c hl, ?_⟩
  have h := (scalar_bounds (by exact_mod_cast hd) hK hm).1
  have hr := T.recenter_work B hd J t S l N A (Edits.Bank.data l (slackRows N S.r)).scores hc hK hm
  unfold slot iterationConstant
  linarith only [hslot t,h,hr]

end Schedule.Trace
end Feasibility
