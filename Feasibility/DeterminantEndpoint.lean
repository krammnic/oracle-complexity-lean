import Feasibility.DeterminantPenalty
import Feasibility.DeterminantSupport

/-!
# Comparison at the final center

We use a global logarithm remainder, avoiding assumptions about Hessians
between a center and a distant comparison point. The proof needs the
centering inequality only in the comparison direction. All row scores
are computed from the actual reference matrix.
-/

noncomputable section
namespace Feasibility.Endpoint

open Progress Determinant

variable {d ι κ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]
variable {U A h h' D Q Q' R T T' : ℝ}

/-- The sum of the tangents in the deleted-row list is nonpositive when
each historical slack still dominates its insertion slack. -/
theorem deleted_sum (ρ r s t : κ → ℝ)
    (hρ : ∀ i, 0 < ρ i) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (h : ∀ i, ρ i ≤ t i) :
    (∑ i, (row 0 (ρ i) (r i) (s i) + slope 0 (r i) (s i) (t i))) ≤ 0 := by
  exact Finset.sum_nonpos (fun i _ => deleted_tangent (hρ i) (hr i) (hs i) (h i))

/-- The active potential including the ridge quadratic Q, cap potential
and accumulated affine term T, with all constants retained. -/
def potential (l : d → ℝ) (M : Matrix ι d ℝ) (ρ r s : ι → ℝ) (Q U A h T : ℝ) :=
  Q + cap U A h + T + volume l (slackRows M r) +
    (∑ i, row (score l (slackRows M r) i) (ρ i) (r i) (s i)) - ζ * Fintype.card ι

/-- The actual directional linear term. R denotes the squared length of
the displacement in the ridge metric, so that Q' - Q - R/2 is the
directional derivative of the ridge quadratic. -/
def change (l : d → ℝ) (M : Matrix ι d ℝ) (r s t : ι → ℝ)
    (Q Q' R A h h' T T' : ℝ) :=
  Q' - Q - R/2 + capSlope A h h' + (T' - T) +
    ∑ i, slope (score l (slackRows M r) i) (r i) (s i) (t i)

/-- The squared length in the current metric. -/
def metricSq (s t : ι → ℝ) (R A h h' : ℝ) :=
  R + capMetric A h h' + ∑ i, (rel (s i) (t i))^2

/-- The determinant and penalty portion of the comparison. -/
theorem comparison_value {l : d → ℝ} (hl : ∀ j, 0 < l j)
    (M : Matrix ι d ℝ) (ρ r t : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, ρ i ≤ t i) (hT : T' ≤ 0) :
    potential l M ρ r t Q' U A h' T' ≤ Q' + cap U A h' + volume l (slackRows M t) := by
  have H := reference_support hl M r t hr (fun i => (hρ i).trans_le (ht i))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    row_comparison (score l (slackRows M r) i) (hρ i) (ht i) (r i))
  have hz : 0 ≤ ζ * (Fintype.card ι : ℝ) := by
    have hz' : 0 < ζ := by norm_num [ζ,w,c]
    positivity
  unfold potential
  linarith only [hT, hs, hz, H]

/-- From directional centering to a bound at any comparison point.
There is no small-displacement hypothesis and no assumed derivative,
convexity, or eigenbasis witness. -/
theorem centered_value {l : d → ℝ} (hl : ∀ j, 0 < l j)
    (M : Matrix ι d ℝ) (ρ r s t : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) (hr : ∀ i, 0 < r i)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hU : 0 < U) (hA : 0 ≤ A) (hh : 0 < h) (hh' : 0 < h') (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hm : D^2 = metricSq s t R A h h')
    (hcenter : -ξ * D ≤ change l M r s t Q Q' R A h h' T T') :
    potential l M ρ r s Q U A h T ≤ potential l M ρ r t Q' U A h' T' + 4*ξ^2/c := by
  unfold metricSq at hm
  have hc := cap_metric_lower hh hA h'
  have hc0 := (sq_nonneg _).trans hc
  have hsum : 0 ≤ ∑ i, (rel (s i) (t i))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound (z : ℝ) (hz : z^2 ≤ D^2) : z ≤ D := by nlinarith
  have hcap := cap_growth hU hA hh hh' hD (bound (rel h h') (by linarith only [hR, hsum, hm, hc]))
  have hdist (i : ι) : rel (s i) (t i) ≤ D := by
    apply bound
    have he := Finset.single_le_sum (f := fun i => (rel (s i) (t i))^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    dsimp only at he
    linarith only [he, hR, hc0, hm]
  have hrow := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    row_growth (projection_row hl (slackRows M r) i).2.1 (hρ i) (hr i)
      (hs i) (ht i) hD (hdist i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hrow
  have hd := center_error hD
  rw [hm] at hd
  unfold change at hcenter
  unfold potential
  linarith only [hd, hcenter, hcap, hrow, mul_le_mul_of_nonneg_right (rate_le hD) hR]

/-- The full endpoint comparison for the active and deleted rows. The
directional centering inequality is the remaining hypothesis on the
center, not a bound on the difference of the two potentials. -/
theorem endpoint_bound {l : d → ℝ} (hl : ∀ j, 0 < l j)
    (M : Matrix ι d ℝ) (ρ r s t : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) (hr : ∀ i, 0 < r i)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, ρ i ≤ t i)
    (hU : 0 < U) (hA : 0 ≤ A) (hh : 0 < h) (hh' : 0 < h') (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hm : D^2 = metricSq s t R A h h')
    (hcenter : -ξ * D ≤ change l M r s t Q Q' R A h h' T T')
    (hT : T' ≤ 0) :
    potential l M ρ r s Q U A h T ≤
      Q' + cap U A h' + volume l (slackRows M t) + 4*ξ^2/c := by
  refine (centered_value hl M ρ r s t hρ hr hs (fun i => (hρ i).trans_le (ht i))
    hU hA hh hh' hR hD hm hcenter).trans ?_
  exact add_le_add_right (comparison_value hl M ρ r t hρ hr ht hT) _

end Feasibility.Endpoint
