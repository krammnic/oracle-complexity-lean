import Feasibility.CenterMatrix

/-! # Local comparisons in the post-edit metric -/
noncomputable section
namespace Feasibility.Center
open Matrix Progress Determinant Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {A h k h' : ℝ} {l : d → ℝ} {b : ι → ℝ}

/-- The metric at a nearby point is within a factor two of the
metric at the origin of the current inner loop. -/
theorem metric_bounds (hl : ∀ j, 0 < l j) (z : d → ℝ) (N : Matrix ι d ℝ)
    (s : ι → ℝ) (hb : ∀ i, 0 < b i) (hs : ∀ i, Close (b i) (s i))
    (hA : 0 ≤ A) (hh : 0 < h) (hk : Close h k) (v : d → ℝ) :
    (v ⬝ᵥ metric l N b z A h *ᵥ v) / 2 ≤ v ⬝ᵥ metric l N s z A k *ᵥ v ∧
    v ⬝ᵥ metric l N s z A k *ᵥ v ≤ 2*(v ⬝ᵥ metric l N b z A h *ᵥ v) := by
  rw [metric_raw l z N b v hA hh,metric_raw l z N s v hA (hk.pos hh)]
  have hr : 0 ≤ ridgeSq l v := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hl _).le (sq_nonneg _)
  have hc := capSec_bound hk hk hh hA
  rw [capSec_same] at hc
  have he (i : ι) : 1/b i^2/2 ≤ 1/s i^2 ∧ 1/s i^2 ≤ 2*(1/b i^2) := by
    simpa only [sq] using (hs i).inv2 (hs i) (hb i)
  constructor
  · have hlo := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (he i).1 (sq_nonneg ((N *ᵥ v) i)))
    simp only [div_mul_eq_mul_div _ (2:ℝ), ← Finset.sum_div] at hlo
    linarith only [hr,hlo,mul_le_mul_of_nonneg_right hc.1 (sq_nonneg (z ⬝ᵥ v))]
  · have hhi := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (he i).2 (sq_nonneg ((N *ᵥ v) i)))
    simp only [mul_assoc, ← Finset.mul_sum] at hhi
    linarith only [hr,hhi,mul_le_mul_of_nonneg_right hc.2 (sq_nonneg (z ⬝ᵥ v))]

/-- Comparison of the secant with the fixed update matrix. All local
bounds refer to the post-edit center, not the previous substep. -/
theorem secant_bounds (hl : ∀ j, 0 < l j) (z : d → ℝ) (N : Matrix ι d ℝ)
    (r s t : ι → ℝ) (hb : ∀ i, 0 < b i) (hr : ∀ i, 0 < r i)
    (hs : ∀ i, Close (b i) (s i)) (ht : ∀ i, Close (b i) (t i))
    (hA : 0 ≤ A) (hh : 0 < h) (hk : Close h k) (hh' : Close h h')
    (M : Matrix d d ℝ) (v : d → ℝ)
    (hlo : v ⬝ᵥ metric l N b z A h *ᵥ v ≤ 2*(v ⬝ᵥ M *ᵥ v))
    (hhi : v ⬝ᵥ M *ᵥ v ≤ 2*(v ⬝ᵥ metric l N b z A h *ᵥ v)) :
    c/8*(v ⬝ᵥ M *ᵥ v) ≤ v ⬝ᵥ secant l z N r s t A k h' *ᵥ v ∧
    v ⬝ᵥ secant l z N r s t A k h' *ᵥ v ≤ 8*(v ⬝ᵥ M *ᵥ v) := by
  rw [metric_raw l z N b v hA hh] at hlo hhi
  rw [secant,shape_form]
  have hreg : 0 ≤ ridgeSq l v := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hl _).le (sq_nonneg _)
  have hcap := capSec_bound hk hh' hh hA
  have hcap0 := mul_nonneg (capK_nonneg hh hA) (sq_nonneg (z ⬝ᵥ v))
  have he (i : ι) : c/4 * (1/(b i)^2) ≤ weights l N r s t i ∧
      weights l N r s t i ≤ 4*(1/(b i)^2) := by
    have H := (projection_row hl (slackRows N r) i).2
    exact rowSec_bound (hs i) (ht i) (hb i) (hr i) H.1 H.2
  have hsum : 0 ≤ ∑ i, 1/(b i)^2 * ((N *ᵥ v) i)^2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  constructor
  · have hrow := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (he i).1 (sq_nonneg ((N *ᵥ v) i)))
    simp only [mul_assoc, ← Finset.mul_sum] at hrow
    unfold c at hrow ⊢
    linarith only [hreg,hcap0,hrow,hhi,
      mul_le_mul_of_nonneg_right hcap.1 (sq_nonneg (z ⬝ᵥ v))]
  · have hrow := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (he i).2 (sq_nonneg ((N *ᵥ v) i)))
    simp only [mul_assoc, ← Finset.mul_sum] at hrow
    linarith only [hreg,hcap0,hrow,hlo,
      mul_le_mul_of_nonneg_right hcap.2 (sq_nonneg (z ⬝ᵥ v))]

theorem close_of_relative {b s : ℝ} (hb : 0 < b) (h : (rel b s)^2 ≤ (1/100)^2) :
    Close b s := by
  have h1 : 99/100 ≤ s/b := by
    unfold rel at h
    nlinarith only [h]
  have h2 : s/b ≤ 101/100 := by
    unfold rel at h
    nlinarith only [h]
  exact ⟨(le_div_iff₀ hb).mp h1,(div_le_iff₀ hb).mp h2⟩

/-- All auxiliary coordinates are defined for every displacement. The
locality proof below ensures that the actual iterations never encounter
a zero or negative slack. -/
def sl (S : State d ι) (N : Matrix ι d ℝ) (v : d → ℝ) (i : ι) :=
  S.s i + (N *ᵥ v) i

def level (S : State d ι) (v : d → ℝ) := S.h + S.z ⬝ᵥ v

def affine (S : State d ι) (v : d → ℝ) := S.T + S.a ⬝ᵥ v

def Local (S : State d ι) (N : Matrix ι d ℝ) (v : d → ℝ) :=
  Close S.h (level S v) ∧ ∀ i, Close (S.s i) (sl S N v i)

def metricAt (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ) (v : d → ℝ) :=
  metric l N (sl S N v) S.z A (level S v)

def gradAt (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ) (v : d → ℝ) :=
  gradient l (S.X+v) S.z S.a N S.r (sl S N v) A (level S v)

def valueAt (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (U A : ℝ) (v : d → ℝ) :=
  potential l N S.ρ S.r (sl S N v) (ridgeSq l (S.X+v)/2) U A (level S v) (affine S v)

variable {S : State d ι} {N : Matrix ι d ℝ} {v : d → ℝ}

omit [DecidableEq d] [Fintype ι] in
theorem Local.pos (hv : Local S N v) : 0 < level S v ∧ ∀ i, 0 < sl S N v i :=
  ⟨hv.1.pos S.hpos, fun i => (hv.2 i).pos (S.slack i)⟩

theorem local_of_primal (hl : ∀ j, 0 < l j) (hA : 0 ≤ A)
    (hv : primal (metric l N S.s S.z A S.h) v ≤ 1/100) : Local S N v := by
  have H := (Real.sqrt_le_iff.mp hv).2
  rw [metric_form l v S.z N S.s (sl S N v) S.slack
    (fun i => by rw [sl,add_sub_cancel_left]) hA S.hpos
    (show S.z ⬝ᵥ v = level S v - S.h by rw [level,add_sub_cancel_left]), metricSq] at H
  have hr : 0 ≤ ridgeSq l v := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hl _).le (sq_nonneg _)
  have hc := cap_metric_lower S.hpos hA (level S v)
  have hsum : 0 ≤ ∑ i, (rel (S.s i) (sl S N v i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · exact close_of_relative S.hpos (by linarith only [hr,H,hc,hsum])
  · intro i
    have he := Finset.single_le_sum (f := fun i => (rel (S.s i) (sl S N v i))^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    dsimp only at he
    exact close_of_relative (S.slack i) (by linarith only [hr,H,(sq_nonneg _).trans hc,he])

end Feasibility.Center
