import Feasibility.CenterDual

/-!
# Recentring the actual post-edit state

Both the norm and potential in this file are computed from the state.
Every point reached by the fixed recurrence stays in the relative
one-percent neighborhood. A step count depending only on the numerical
constants works in every dimension and for every number of retained rows.
-/
noncomputable section
namespace Feasibility.Center
open Matrix Progress Determinant Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {A U before : ℝ} {l : d → ℝ} {S : State d ι} {N : Matrix ι d ℝ}
variable {M : Matrix d d ℝ} {e : Edit}

/-- Displacement from the pre-recentring position. The gradient at the
updated point uses the actual slacks there, and M is kept fixed. -/
def iter (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ) (M : Matrix d d ℝ) :
    ℕ → d → ℝ
  | 0 => 0
  | i+1 =>
    let v := iter S l N A M i
    v - (1/8:ℝ) • (M⁻¹ *ᵥ gradAt S l N A v)

def grad (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ)
    (M : Matrix d d ℝ) (i : ℕ) :=
  gradAt S l N A (iter S l N A M i)

theorem iter_step (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ)
    (M : Matrix d d ℝ) (i : ℕ) :
    iter S l N A M (i+1) =
      iter S l N A M i - (1/8:ℝ) • (M⁻¹ *ᵥ grad S l N A M i) := by
  rw [iter,grad]

theorem grad_start (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ) (A : ℝ)
    (M : Matrix d d ℝ) : grad S l N A M 0 = initial S l N A := by
  rw [grad,iter,grad_zero]

theorem base_pos (hl : ∀ j, 0 < l j) (S : State d ι) (N : Matrix ι d ℝ) (A : ℝ) :
    (base S l N A).PosDef := gram_pos hl _

theorem Model.start (hm : Model (base S l N A) M) (hl : ∀ j, 0 < l j)
    (hg : dual (base S l N A) (initial S l N A) ≤ 2*ξ + perturbation e) :
    dual M (grad S l N A M 0) ≤ 3/2*(2*ξ + perturbation e) := by
  have hk := base_pos hl S N A
  have hp := hm.pos hk
  rw [grad_start]
  refine (dual_compare hk hp _ (by norm_num : (0:ℝ) < 3/2) ?_).trans
    (mul_le_mul_of_nonneg_left hg (by norm_num))
  intro v
  linarith only [hm.low v,form_nonneg hp v]

theorem Model.travel (hm : Model (base S l N A) M) (hl : ∀ j, 0 < l j) (i : ℕ) :
    primal (base S l N A) (iter S l N A M i) ≤ 2*Determinant.travel M (grad S l N A M) i := by
  have hp := hm.pos (base_pos hl S N A)
  refine (hm.near hp _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact travel_bound hp (iter S l N A M) _ (iter.eq_1 ..)
    (fun j _ => iter_step S l N A M j)

/-- The old and proposed endpoints are both local when the proposed
path length is small. This is measured *before* using contraction. -/
theorem local_step (hm : Model (base S l N A) M) (hl : ∀ j, 0 < l j)
    (hA : 0 ≤ A) (i : ℕ) (ht : 2*travel M (grad S l N A M) (i+1) ≤ 1/100) :
    ∃ H : Matrix d d ℝ, H.IsHermitian ∧
      (∀ x : d → ℝ, c/8*(x ⬝ᵥ M *ᵥ x) ≤ x ⬝ᵥ H *ᵥ x) ∧
      (∀ x : d → ℝ, x ⬝ᵥ H *ᵥ x ≤ 8*(x ⬝ᵥ M *ᵥ x)) ∧
      grad S l N A M (i+1) = grad S l N A M i -
        (1/8:ℝ) • (H *ᵥ M⁻¹ *ᵥ grad S l N A M i) := by
  have hprev : 2*travel M (grad S l N A M) i ≤ 1/100 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) ht
    rw [travel,travel, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
  have hv := local_of_primal (S := S) (N := N) hl hA ((hm.travel hl i).trans hprev)
  have hu := local_of_primal (S := S) (N := N) hl hA ((hm.travel hl (i+1)).trans ht)
  exact secant_update hl hA hm hv hu (iter_step S l N A M i)

theorem local_contraction (hm : Model (base S l N A) M) (hl : ∀ j, 0 < l j)
    (hA : 0 ≤ A) (i : ℕ) (ht : 2*travel M (grad S l N A M) (i+1) ≤ 1/100) :
    dual M (grad S l N A M (i+1)) ≤ rate * dual M (grad S l N A M i) := by
  obtain ⟨H,hH,hlo,hhi,hstep⟩ := local_step hm hl hA i ht
  exact matrix_contraction (hm.pos (base_pos hl S N A)) hH hlo hhi hstep

theorem travel_step (M : Matrix d d ℝ) (G : ℕ → d → ℝ) (i : ℕ) :
    travel M G (i+1) ≤ travel M G i + dual M (G i)/8 := by
  rw [travel,travel,Finset.sum_range_succ]

/-- Every intermediate center is admissible, including the final one. -/
theorem inside (hm : Model (base S l N A) M) (hl : ∀ j, 0 < l j) (hA : 0 ≤ A)
    (hg : dual (base S l N A) (initial S l N A) ≤ 2*ξ + perturbation e) (j : ℕ) :
    Local S N (iter S l N A M j) := by
  let G := grad S l N A M
  have ht := (initial_norm e (hm.start hl hg)).trans (limit_top e)
  have H := (Progress.path (N := j) (fun i => dual M (G i)) (travel M G)
    (fun _ => Real.sqrt_nonneg _) (by simp [travel]) ht
    (fun i _ => travel_step M G i) (fun i _ => local_contraction hm hl hA i)).1
  have h1 : travel M G j ≤ 8*top/c := by
    exact (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (Real.sqrt_nonneg _)) cpos.le)).trans
      (H.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (by norm_num)) cpos.le))
  refine local_of_primal hl hA ((hm.travel hl j).trans ?_)
  exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans
    (short_path.le.trans (by norm_num))

/-- The constants choose the count once, before choosing dimensions. -/
def steps := Classical.choose fixed_steps

theorem steps_spec : 2 * top * rate ^ steps ≤ ξ := Classical.choose_spec fixed_steps

/-- All analytic hypotheses of matrix_recenter are discharged here.
Using its underlying scalar theorem with steps_spec keeps the fixed count
explicitly independent of the dimension. -/
theorem recentered (hm : Model (base S l N A) M) (hl : ∀ j, 0 < l j)
    (hU : 0 < U) (hA : 0 ≤ A)
    (hg : dual (base S l N A) (initial S l N A) ≤ 2*ξ + perturbation e)
    (he : before + gain e ≤ S.value l N U A) :
    let v := iter S l N A M steps
    primal (base S l N A) v < 1/1000 ∧
      dual (metricAt S l N A v) (gradAt S l N A v) ≤ ξ ∧
      before + α ≤ valueAt S l N U A v := by
  let v := iter S l N A M steps
  let G := grad S l N A M
  have hv : Local S N v := inside hm hl hA hg steps
  have hM := hm.pos (base_pos hl S N A)
  have hJ : (metricAt S l N A v).PosDef := gram_pos hl _
  refine Progress.recenter e (fun i => dual M (G i)) (travel M G) steps_spec
    (fun _ => Real.sqrt_nonneg _) (by simp [travel]) (hm.start hl hg)
    (fun i _ => travel_step M G i) (fun i _ => local_contraction hm hl hA i)
    (hm.travel hl steps) ?_ he ?_
  · exact dual_compare hM hJ _ (by norm_num : (0:ℝ) < 2)
      (by intro x; norm_num; exact hm.final hl hA hv x)
  · have hh := tangent hl hU hA hv
    have hu := travel_bound (N := steps) hM (iter S l N A M) G
      (by rw [iter]) (fun i _ => iter_step S l N A M i)
    change primal M v ≤ travel M G steps at hu
    have h0 : G 0 = initial S l N A := grad_start S l N A M
    rw [← h0] at hh
    change S.value l N U A - dual M (G 0) * travel M G steps ≤ valueAt S l N U A v
    linarith only [hh, dual_pairing hM v (G 0),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ dual M (G 0) from Real.sqrt_nonneg _)]

end Feasibility.Center
