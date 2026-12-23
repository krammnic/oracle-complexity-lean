import Feasibility.ReductionsError

/-! # Exact forward differences and the trial point in Appendix G -/
noncomputable section
namespace Feasibility.Reductions.Error

open scoped RealInnerProductSpace
open Acceleration
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {δ L h t θ F A B ε s : ℝ} {x y z g q o : X} {f : X → ℝ} {G : X → X}

section Difference

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

def forward (f : V → ℝ) (q : V) (s : ℝ) : V :=
  (WithLp.equiv 2 (ι → ℝ)).symm
    (fun i => (f (q + EuclideanSpace.single i s) - f q)/s)

theorem forward_norm {f : V → ℝ} {G : V → V}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (hp : 0 < L)
    (q : V) (hs : 0 < s) :
    ‖forward f q s - G q‖ ≤ L*s/2*Real.sqrt (Fintype.card ι) := by
  have he (i : ι) : ‖(forward f q s - G q) i‖ ≤ L*s/2 := by
    have hh := remainder hf hL q (EuclideanSpace.single i s)
    rw [EuclideanSpace.inner_single_right,EuclideanSpace.norm_single,
      Real.norm_eq_abs,abs_of_pos hs] at hh
    simp only [starRingEnd_apply, star_trivial] at hh
    change ‖(f (q+EuclideanSpace.single i s)-f q)/s - G q i‖ ≤ _
    have hid (a b : ℝ) : a/s-b = (a-s*b)/s := by field_simp
    rw [Real.norm_eq_abs, hid, abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    linarith only [hh]
  have hw := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (he i) 2)
  rw [← PiLp.norm_sq_eq_of_L2, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hw
  have hsq : (L*s/2*Real.sqrt (Fintype.card ι))^2 = (Fintype.card ι:ℝ)*(L*s/2)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  exact le_of_sq_le_sq (hw.trans_eq hsq.symm) (by positivity)

theorem forward_accuracy {f : V → ℝ} {G : V → V}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (hp : 0 < L)
    (hn : 0 < (Fintype.card ι : ℝ)) (q : V) (hε : 0 < ε)
    (hs : s = 2*ε/(L*Real.sqrt (Fintype.card ι))) :
    ‖forward f q s - G q‖ ≤ ε := by
  have hn' := Real.sqrt_pos.mpr hn
  refine (forward_norm hf hL hp q (show 0 < s by rw [hs]; positivity)).trans_eq ?_
  rw [hs]
  field_simp
  ring

end Difference

/-- A trial with an approximate gradient, evaluated by exact value. -/
theorem value_trial (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (hp : 0 < L)
    (he : ‖g-G q‖ ≤ ε) :
    f (q-(2*L)⁻¹ • g) ≤ f q - ‖g‖^2/(4*L) + ε^2/(2*L) := by
  have hu := upper hf hL q (-((2*L)⁻¹ • g))
  rw [← sub_eq_add_neg,inner_neg_right,real_inner_smul_right,
    norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2*L)⁻¹)] at hu
  have hh := real_inner_le_norm (g-G q) g
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hh
  have hy : ‖g‖^2-⟪G q,g⟫ ≤ ε*‖g‖ :=
    hh.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  apply hu.trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*L)
  have he1 : 8*L*(f q + -((2*L)⁻¹ * ⟪G q,g⟫) + L/2*((2*L)⁻¹ * ‖g‖)^2) =
      8*L*f q - 4*⟪G q,g⟫ + ‖g‖^2 := by field_simp; ring
  have he2 : 8*L*(f q - ‖g‖^2/(4*L) + ε^2/(2*L)) =
      8*L*f q - 2*‖g‖^2 + 4*ε^2 := by field_simp; ring
  rw [he1,he2]
  linarith only [hy,sq_nonneg (‖g‖-2*ε)]

theorem value_margin (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ Set.univ f) (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hp : 0 < L) (hh : 0 < h) (hA : 0 ≤ A) (hθ : θ = h/(h+A))
    (ht : h = F-t) (hq : q = (1-θ) • y + θ • z) (hy : f y ≤ F)
    (he : ‖g-G q‖ ≤ ε) (he₁ : ε^2 ≤ L*θ*δ/4)
    (he₂ : ε*‖z-x‖ ≤ δ/8) (hs : F - f (q-(2*L)⁻¹ • g) < θ*h/2) :
    δ/4+‖g‖*Real.sqrt (A/(2*L)) ≤ ⟪g,z-x⟫+(f x+δ/2-t) := by
  have hpos : 0 < θ := by rw [hθ]; positivity
  have hu : θ ≤ 1 := by rw [hθ]; exact (div_le_one (by positivity)).mpr (by linarith)
  have hc' := extrapolate ht hpos hu hq (by simpa only [add_zero] using hy : f y ≤ F+0)
    (support hf hc q) x
  have h1 : ε^2/(2*L) ≤ θ*δ/8 := (div_le_iff₀ (by positivity : 0 < 2*L)).mpr
    (by linarith only [he₁])
  have h2 := (real_inner_le_norm (G q-g) (z-x))
  rw [inner_sub_left,norm_sub_rev (G q) g] at h2
  have ht' := h2.trans ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans he₂)
  have hr := Smooth.split_margin (by positivity : 0 < 2*L) hh hA hθ ‖g‖
  rw [show (2:ℝ)*(2*L) = 4*L by ring] at hr
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hc',hs,h1,hr,mul_le_mul_of_nonneg_left ht' hpos.le,
    value_trial hf hL hp he]


section Combined
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

/-- A single cut built entirely from the exact value samples of Appendix G.
The only use of G is in the smoothness assumptions and the proof. -/
theorem forward_cut {f : V → ℝ} {G : V → V} {q x z y o : V} {D : ℝ}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ Set.univ f) (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hn : 0 < (Fintype.card ι : ℝ)) (hD : 0 < D) (hx : ‖x-o‖ ≤ D)
    (hp : 0 < L) (hh : 0 < h) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hθ : θ = h/(h+A)) (ht : h = F-t) (hq : q = (1-θ) • y + θ • z) (hy : f y ≤ F)
    (hB : B = ‖z-q‖ + ‖q-o‖ + D)
    (hε : ε = min (Real.sqrt (L*θ*δ)/2) (δ/(8*B)))
    (hs : s = 2*ε/(L*Real.sqrt (Fintype.card ι))) :
    let g := forward f q s
    F-f (q-(2*L)⁻¹ • g) < θ*h/2 →
      δ/4+‖g‖*Real.sqrt (A/(2*L)) ≤ ⟪g,z-x⟫+(f x+δ/2-t) := by
  have hθ' : 0 < θ := by rw [hθ]; positivity
  have hB' : 0 < B := by rw [hB]; positivity
  have he : 0 < ε := by rw [hε]; positivity
  have he1 : ε^2 ≤ L*θ*δ/4 := by
    have hu : ε ≤ Real.sqrt (L*θ*δ)/2 := hε.trans_le (min_le_left _ _)
    refine (pow_le_pow_left₀ he.le hu 2).trans_eq ?_
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hdist : ‖z-x‖ ≤ B := by
    have h1 := norm_sub_le (z-q) (x-q)
    have h2 := norm_sub_le (q-o) (x-o)
    rw [sub_sub_sub_cancel_right, norm_sub_rev x q] at h1
    rw [sub_sub_sub_cancel_right] at h2
    linarith only [h1,h2,hx,hB]
  have he2 : ε*‖z-x‖ ≤ δ/8 := by
    have hu : ε ≤ δ/(8*B) := hε.trans_le (min_le_right _ _)
    have hv := (le_div_iff₀ (by positivity : 0 < 8*B)).mp hu
    exact (mul_le_mul_of_nonneg_left hdist he.le).trans (by linarith only [hv])
  exact value_margin hf hc hL hp hh hA hθ ht hq hy
    (forward_accuracy hf hL hp hn q he hs) he1 he2

end Combined
end Feasibility.Reductions.Error
