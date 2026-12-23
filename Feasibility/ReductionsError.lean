import Feasibility.ReductionsAcceleration

/-! # Inexact smooth replies and lifted margins (Appendix G) -/
noncomputable section
namespace Feasibility.Reductions.Error

open scoped RealInnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {δ L τ w d h t θ F v A : ℝ} {x y z g q u : X} {f : X → ℝ}

def Reply (f : X → ℝ) (q g : X) (v L τ : ℝ) : Prop :=
  ∀ u, 0 ≤ f u - v - ⟪g,u-q⟫ ∧ f u - v - ⟪g,u-q⟫ ≤ L/2*‖u-q‖^2 + τ

theorem initial (hr : Reply f q g v L τ) : f q - τ ≤ v ∧ v ≤ f q := by
  have hh := hr q
  simp only [sub_self,inner_zero_right,sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_add] at hh
  constructor <;> linarith only [hh.1, hh.2]

theorem trial (hL : 0 < L) (hr : Reply f q g v L τ) :
    f (q-L⁻¹ • g) ≤ v - ‖g‖^2/(2*L) + τ := by
  have hh := (hr (q-L⁻¹ • g)).2
  rw [sub_right_comm q,sub_self,zero_sub,inner_neg_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL)] at hh
  have he : L/2 * (L⁻¹*‖g‖)^2 - L⁻¹*‖g‖^2 = -(‖g‖^2/(2*L)) := by
    field_simp
    ring
  linarith only [hh,he]

/-- A common interpolation argument covers inexact and value-only caps. -/
theorem interpolate (hw : 0 < w) (hw' : 2*w ≤ 1) (hh : 0 < h) (ht : 0 < θ)
    (hc : ConvexOn ℝ Set.univ f) (hy : f y ≤ F+τ) (hu : f u ≤ F-d+τ)
    (hs : θ*h/2 ≤ d) :
    let a := w*θ*h/d
    0 < a ∧ a ≤ 2*w ∧ f ((1-a) • y + a • u) ≤ F-w*θ*h+τ := by
  let a := w*θ*h/d
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hs
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 2*w := (div_le_iff₀ hd).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hs hw.le])
  have ht' := sub_nonneg.mpr (hb.trans hw')
  have hj := hc.2 (Set.mem_univ y) (Set.mem_univ u) ht' ha.le (by ring)
  simp only [smul_eq_mul] at hj
  have he : a*d = w*θ*h := div_mul_cancel₀ _ hd.ne'
  refine ⟨ha,hb,?select⟩
  case select =>
    change f ((1-a) • y + a • u) ≤ F-w*θ*h+τ
    linarith only [hj,he,mul_le_mul_of_nonneg_left hy ht',mul_le_mul_of_nonneg_left hu ha.le]

theorem cap (hL : 0 < L) (hr : Reply f q g v L τ)
    (hw : 0 < w) (hw' : 2*w ≤ 1) (hh : 0 < h) (ht : 0 < θ)
    (hc : ConvexOn ℝ Set.univ f) (hy : f y ≤ F+τ)
    (hd : d = F-v+‖g‖^2/(2*L)) (hs : θ*h/2 ≤ d) :
    let a := w*θ*h/d
    0 < a ∧ a ≤ 2*w ∧ f ((1-a) • y + a • (q-L⁻¹ • g)) ≤ F-w*θ*h+τ :=
  interpolate hw hw' hh ht hc hy (by linarith only [trial hL hr, hd]) hs

theorem extrapolate (ht : h = F-t) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hq : q = (1-θ) • y + θ • z) (hy : f y ≤ F+τ)
    (hl : ∀ b, v + ⟪g,b-q⟫ ≤ f b) (x : X) :
    θ*h + v - F - (1-θ)*τ ≤ θ * (⟪g,z-x⟫ + f x - t) := by
  have hi : ⟪g,q⟫ = (1-θ)*⟪g,y⟫+θ*⟪g,z⟫ := by
    rw [hq,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hx := hl x
  have h := (hl y).trans hy
  rw [inner_sub_right] at hx h ⊢
  rw [ht]
  linarith only [hi,mul_le_mul_of_nonneg_left hx hθ.le,
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hθ')]

theorem cut (hr : Reply f q g v L τ) (hh : 0 < h) (hA : 0 ≤ A)
    (hθ : θ = h/(h+A)) (ht : h = F-t) (hq : q = (1-θ) • y + θ • z)
    (hy : f y ≤ F+τ) (hs : F-v+‖g‖^2/(2*L) < θ*h/2) (x : X) (δ : ℝ) :
    δ/2+h/2+‖g‖^2/(2*L*θ)-A/h*τ ≤ ⟪g,z-x⟫+(f x+δ/2-t) := by
  have hp : 0 < θ := by rw [hθ]; positivity
  have hu : θ ≤ 1 := by rw [hθ]; exact (div_le_one (by positivity)).mpr (by linarith)
  have he : θ*(A/h) = 1-θ := by rw [hθ]; field_simp; ring
  have hl (b : X) : v + ⟪g,b-q⟫ ≤ f b := by linarith only [(hr b).1]
  have hc := extrapolate ht hp hu hq hy hl x
  have hi : θ*(‖g‖^2/(2*L*θ)) = ‖g‖^2/(2*L) := by
    rw [← div_div, mul_div_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ hp
  linarith only [hc,hs,hi,congrArg (fun a : ℝ => a*τ) he]

theorem margin (hr : Reply f q g v L τ) (hL : 0 < L) (hh : 0 < h) (hA : 0 ≤ A)
    (hθ : θ = h/(h+A)) (ht : h = F-t) (hq : q = (1-θ) • y + θ • z)
    (hy : f y ≤ F+τ) (hs : F-v+‖g‖^2/(2*L) < θ*h/2) (x : X)
    (he : A/h*τ ≤ δ/4) :
    δ/4+‖g‖*Real.sqrt (A/(2*L)) ≤ ⟪g,z-x⟫+(f x+δ/2-t) := by
  have hp : 0 < θ := by rw [hθ]; positivity
  have hh' : ‖g‖*Real.sqrt (A/L) ≤ h/2+‖g‖^2/(2*L*θ) := by
    have hi : θ*(‖g‖^2/(2*L*θ)) = ‖g‖^2/(2*L) := by
      rw [← div_div, mul_div_cancel₀ _ hp.ne']
    apply le_of_mul_le_mul_left _ hp
    linarith only [Smooth.split_margin hL hh hA hθ ‖g‖,hi]
  have ha := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hA hL (by linarith : L ≤ 2*L))
  linarith only [cut hr hh hA hθ ht hq hy hs x δ, he, hh',
    mul_le_mul_of_nonneg_left ha (norm_nonneg g)]

end Feasibility.Reductions.Error
