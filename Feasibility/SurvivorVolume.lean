import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The volume retained by a shifted cut in Appendix E

Contracting toward either end of a wide direction gives the estimate
directly for Lebesgue measure. No bound on section area is required.
The central halfspace estimate is explicit. The proof works for any
point at which each relevant central halfspace retains a third.
-/

noncomputable section
namespace Feasibility.Survivors
open MeasureTheory

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {P : Set (Space d)} {δ : ℝ}

def side (P : Set (Space d)) (f : Space d →ₗ[ℝ] ℝ) (b : ℝ) :=
  P ∩ {x | b ≤ f x}

theorem compact_side (hp : IsCompact P) (f : Space d →ₗ[ℝ] ℝ) (b : ℝ) :
    IsCompact (side P f b) :=
  hp.inter_right (isClosed_le continuous_const f.continuous_of_finiteDimensional)

theorem convex_side (hp : Convex ℝ P) (f : Space d →ₗ[ℝ] ℝ) (b : ℝ) :
    Convex ℝ (side P f b) :=
  hp.inter (convex_halfSpace_ge f.isLinear b)

private theorem contract_mem (hp : Convex ℝ P) {x z : Space d} (hx : x ∈ P) (hz : z ∈ P)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : AffineMap.homothety x r z ∈ P := by
  have h := hp hz hx hr (sub_nonneg.mpr hr') (by ring)
  change r • (z - x) + x ∈ P
  rw [smul_sub, sub_add_eq_add_sub]
  rwa [sub_smul, one_smul, ← add_sub_assoc] at h

private theorem contract_eval (f : Space d →ₗ[ℝ] ℝ) (x z : Space d) (r : ℝ) :
    f (AffineMap.homothety x r z) = r * (f z - f x) + f x := by
  change f (r • (z - x) + x) = _
  rw [map_add, map_smul, map_sub, smul_eq_mul]

private theorem contract_volume {U V : Set (Space d)} (x : Space d) (r : ℝ)
    (hr : 0 ≤ r) (hpow : 9/10 ≤ r^d) (hfin : volume V ≠ ⊤)
    (h : AffineMap.homothety x r '' U ⊆ V) :
    9/10 * volume.real U ≤ volume.real V := by
  have hle := measureReal_mono h hfin
  unfold Measure.real at hle
  rw [Measure.addHaar_image_homothety, Module.finrank_pi, Fintype.card_fin,
    abs_of_nonneg (pow_nonneg hr _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)] at hle
  exact (mul_le_mul_of_nonneg_right hpow measureReal_nonneg).trans hle

/-- A width of δ²/2 in the unnormalized direction accommodates
a shift of 4δ³, provided 160 d δ ≤ 1. -/
theorem retain_quarter (hd : 1 ≤ d) (hδ : 0 < δ) (hs : 160 * d * δ ≤ 1)
    (hk : IsCompact P) (hv : Convex ℝ P) (f : Space d →ₗ[ℝ] ℝ) (b : ℝ)
    (hc : volume.real P / 3 ≤ volume.real (side P f b))
    (hw : ∃ x ∈ P, ∃ y ∈ P, δ^2 / 2 ≤ f x - f y) :
    volume.real P / 4 ≤ volume.real (side P f (b + 4*δ^3)) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hw
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  let r := 1 - 16*δ
  have hr : 0 < r := by
    unfold r
    linarith only [hs, mul_le_mul_of_nonneg_right hd' hδ.le]
  have hr' : r ≤ 1 := by unfold r; linarith
  have hpow : 9/10 ≤ r^d := by
    have hh : -2 ≤ -(16*δ) := by unfold r at hr; linarith
    rw [show r = 1 + -(16*δ) by rfl]
    exact le_trans (by linarith only [hs]) (one_add_mul_le_pow hh d)
  have hn : 0 ≤ volume.real P := measureReal_nonneg
  by_cases hh : δ^2 / 4 ≤ f x - b
  · have h := contract_volume (U := side P f b) (V := side P f (b + 4*δ^3))
        x r hr.le hpow (compact_side hk _ _).measure_lt_top.ne (by
      rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
      refine ⟨contract_mem hv hx hz hr.le hr', ?_⟩
      change b ≤ f z at hz'
      change b + 4*δ^3 ≤ f _
      rw [contract_eval]
      have hz'' := mul_le_mul_of_nonneg_left hz' hr.le
      unfold r at hz'' ⊢
      linarith only [hz'',mul_le_mul_of_nonneg_left hh hδ.le])
    linarith only [h,hc,hn]
  · have hy' : δ^2 / 4 ≤ b - f y := by linarith only [hh,hxy]
    have hfin : volume P ≠ ⊤ := hk.measure_lt_top.ne
    have h := contract_volume (U := P \ side P f (b + 4*δ^3)) (V := P \ side P f b)
        y r hr.le hpow (measure_ne_top_of_subset Set.diff_subset hfin) (by
      rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
      refine ⟨contract_mem hv hy hz hr.le hr', fun he => ?_⟩
      have hz'' : f z < b + 4*δ^3 := lt_of_not_ge fun hz0 => hz' ⟨hz,hz0⟩
      have hle : b ≤ f (AffineMap.homothety y r z) := he.2
      rw [contract_eval] at hle
      have hlt := mul_lt_mul_of_pos_left hz'' hr
      unfold r at hle hlt
      linarith only [hle,hlt,mul_le_mul_of_nonneg_left hy' hδ.le, pow_nonneg hδ.le 4])
    have hdiff (a : ℝ) : volume.real (P \ side P f a) =
        volume.real P - volume.real (side P f a) :=
      measureReal_diff Set.inter_subset_left (compact_side hk f a).measurableSet hfin
    rw [hdiff, hdiff] at h
    linarith only [h,hc,hn]

end Feasibility.Survivors
