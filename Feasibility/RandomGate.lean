import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The separating plane at a failed randomized gate. We use the residual
form of the affine functional, which combines the graph-normal terms
before taking inner products. Both versions of the randomized construction
use this plane.
-/

open scoped RealInnerProductSpace
noncomputable section
namespace Feasibility.RandomGate
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {M : X →ₗ[ℝ] X} {g b u z x y V : X} {η γ r d a ε : ℝ}

def plane (M : X →ₗ[ℝ] X) (g b u z : X) (η γ : ℝ) (x y : X) : ℝ :=
  ⟪b, y - M x⟫ + η * ⟪g - γ • u, x - z⟫

theorem normal (hg : ‖g‖ ≤ 2) (hu : ‖u‖ = 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 2) :
    ‖g - γ • u‖ ≤ 4 := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg hγ, hu, mul_one]
  linarith

/-- Rounding error cannot reverse the query-side sign. The direction at
the reference point itself can be chosen arbitrarily. -/
theorem rounded (hg : ‖g‖ ≤ 2) (hu : ‖u‖ = 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 2)
    (ht : ⟪g, u⟫ ≤ γ / 2)
    (hr : x ≠ z → ‖‖x-z‖⁻¹ • (x-z) - u‖ ≤ γ/8) :
    ⟪g - γ • u, x-z⟫ ≤ 0 := by
  by_cases hx : x = z
  · simp [hx]
  let v := ‖x-z‖⁻¹ • (x-z)
  have he := (le_abs_self _).trans (abs_real_inner_le_norm (g - γ • u) (v-u))
  have hs := he.trans (mul_le_mul (normal hg hu hγ hγ') (hr hx) (norm_nonneg _) (by norm_num))
  rw [inner_sub_right, inner_sub_left _ _ u, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu] at hs
  have hn : ⟪g - γ • u, v⟫ ≤ 0 := by linarith
  have hv : ‖x-z‖ • v = x-z := smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) _
  have hf := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (x-z)) hn
  rwa [← real_inner_smul_right, hv] at hf

theorem excludes (hg : ‖g‖ ≤ 2) (hu : ‖u‖ = 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 2)
    (hη : 0 ≤ η) (ht : ⟪g, u⟫ ≤ γ / 2)
    (hr : x ≠ z → ‖‖x-z‖⁻¹ • (x-z) - u‖ ≤ γ/8)
    (hres : ⟪b, y - M x⟫ < a*η*r/4) : plane M g b u z η γ x y < a*η*r/4 :=
  (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hη (rounded hg hu hγ hγ' ht hr))).trans_lt hres

/-- A flag together with the failed private test retains the entire ball.
This even allows independent perturbations of size ε in the two blocks. -/
theorem retains (hM : ∀ t, ‖M t‖ ≤ ‖t‖)
    (hg : ‖g‖ ≤ 2) (hu : ‖u‖ = 1) (hb : ‖b‖ ≤ d)
    (hγ : 0 < γ) (hγ' : γ ≤ 2) (hη : 0 < η) (hd : 4*η ≤ d)
    (hr : 0 < r) (ha : a < ⟪g, V⟫) (ht : ⟪u, V⟫ ≤ a/(2*γ))
    (hsmall : 3*d*ε < a*η*r/4) (dx dy : X) (hx : ‖dx‖ ≤ ε) (hy : ‖dy‖ ≤ ε) :
    a*η*r/4 < plane M g b u z η γ (z + r • V + dx) (M (z + r • V) + dy) := by
  have hd' := (norm_nonneg _).trans hb
  have hε := (norm_nonneg _).trans hx
  have e₁ : -(d * (2*ε)) ≤ ⟪b, dy - M dx⟫ := by
    apply neg_le_of_abs_le
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hb ((norm_sub_le _ _).trans (by linarith [hM dx])) (norm_nonneg _) hd')
  have e₂ : -(4 * ε) ≤ ⟪g - γ • u, dx⟫ :=
    neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (normal hg hu hγ.le hγ') hx (norm_nonneg _) (by norm_num)))
  have e₃ : a/2 < ⟪g - γ • u, V⟫ := by
    rw [inner_sub_left, real_inner_smul_left]
    linarith [(le_div_iff₀ (by positivity : 0 < 2*γ)).mp ht]
  have e₄ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left e₃ hr) hη
  have e₅ := mul_le_mul_of_nonneg_left e₂ hη.le
  have e₆ := mul_le_mul_of_nonneg_right hd hε
  unfold plane
  rw [map_add M (z + r • V), add_sub_add_left_eq_sub,
    show z + r • V + dx - z = r • V + dx by rw [add_assoc, add_sub_cancel_left],
    inner_add_right, real_inner_smul_right]
  linarith only [e₁,e₄,e₅,e₆,hsmall]

end Feasibility.RandomGate
