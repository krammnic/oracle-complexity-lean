import Feasibility.EditReference

/-! # Cap gradient changes and comparison of pre- and post-edit metrics -/

noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {l : d → ℝ} {M : Matrix d d ℝ}

def nextCap (A h : ℝ) := h - w*h^2/(h+A)

theorem cap_bounds {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h) :
    0 < nextCap A h ∧ nextCap A h ≤ h := by
  have hw := wpos
  have hu : w < 1 := by norm_num [w,c]
  unfold nextCap
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  exact ⟨by linarith only [mul_lt_mul_of_pos_right hu (sq_pos_of_pos hh),mul_nonneg hh.le hA],
    sub_le_self _ (by positivity)⟩

theorem scalar_cap {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h) :
    let t := nextCap A h
    |(1+A/t)/t - (1+A/h)/h| * (Real.sqrt (Center.capK A t))⁻¹ ≤ perturbation .cap := by
  let t := nextCap A h
  let u := w*h/(h+A)
  let b := (1-u)⁻¹
  let k := b^2 + 2*(A/h)*b^3
  obtain ⟨ht,hth⟩ := cap_bounds hA hh
  have h1 : 0 ≤ (1+A/t)/t - (1+A/h)/h := by
    refine sub_nonneg.mpr (div_le_div₀ (by change 0 ≤ 1+A/nextCap A h; positivity) ?_ ht hth)
    exact add_le_add_left (div_le_div_of_nonneg_left hA ht hth) _
  have hw : u*(1 + A/h) = w := by unfold u; field_simp
  have hu : 0 ≤ u := by have := wpos; unfold u; positivity
  have he : t = h*(1-u) := by unfold t nextCap u; field_simp; ring
  have hv : 0 < 1-u := pos_of_mul_pos_right (he ▸ ht : 0 < h*(1-u)) hh.le
  have hk : Center.capK A t = k/h^2 := by
    rw [he]
    unfold Center.capK k b
    field_simp
    ring
  have hg : (1+A/t)/t - (1+A/h)/h = (b + (A/h)*b^2 - (1+A/h))/h := by
    rw [he]
    unfold b
    field_simp
    ring
  have H := Progress.cap_gradient (div_nonneg hA hh.le) hu hw
  change _ ≤ perturbation .cap
  rw [abs_of_nonneg h1,hg,hk,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hh.le,
    inv_div,div_mul_div_cancel₀ hh.ne']
  exact H

theorem cap_gradient_change (hl : ∀ j, 0 < l j) (u z t : d → ℝ) (N : Matrix ι d ℝ)
    (r s : ι → ℝ) {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h) :
    dual (metric l N s z A (nextCap A h))
      (gradient l u z t N r s A (nextCap A h) - gradient l u z t N r s A h) ≤
          perturbation .cap := by
  let H := nextCap A h
  have hid : gradient l u z t N r s A H - gradient l u z t N r s A h =
      -(((1+A/H)/H - (1+A/h)/h) • z) := by
    rw [gradient,gradient,sub_smul]
    abel
  rw [hid,dual_neg,Center.dual_smul]
  exact (mul_le_mul_of_nonneg_left (Center.dual_cap hl N s z hA (cap_bounds hA hh).1)
    (abs_nonneg _)).trans (scalar_cap hA hh)

theorem cap_compare (hl : ∀ j, 0 < l j) (N : Matrix ι d ℝ) (s : ι → ℝ)
    (z : d → ℝ) {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h) (v : d → ℝ) :
    v ⬝ᵥ metric l N s z A h *ᵥ v ≤ 4 * (v ⬝ᵥ metric l N s z A (nextCap A h) *ᵥ v) := by
  obtain ⟨ht,hle⟩ := cap_bounds hA hh
  have hK : Center.capK A h ≤ Center.capK A (nextCap A h) :=
    add_le_add (div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ ht.le hle 2))
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ht.le hle 3))
  have hk : (metric l N s z A h).PosDef := gram_pos hl _
  have H := form_nonneg hk v
  rw [Center.metric_raw l z N s v hA hh] at H ⊢
  rw [Center.metric_raw l z N s v hA ht]
  linarith only [H,mul_le_mul_of_nonneg_right hK (sq_nonneg (z ⬝ᵥ v))]

theorem insertion_compare (hl : ∀ j, 0 < l j) (N : Matrix ι d ℝ) (a : d → ℝ)
    (s : ι → ℝ) (p : ℝ) (z : d → ℝ) (A h : ℝ) (v : d → ℝ) :
    v ⬝ᵥ metric l N s z A h *ᵥ v ≤
      4 * (v ⬝ᵥ metric l (attach N a) (extend s p) z A h *ᵥ v) := by
  have hk : (metric l N s z A h).PosDef := gram_pos hl _
  rw [form_attach]
  linarith only [form_nonneg hk v,sq_nonneg (scaled a p ⬝ᵥ v)]

theorem deletion_compare (hl : ∀ j, 0 < l j) (N : Matrix ι d ℝ) (a : d → ℝ)
    (r s : ι → ℝ) (z : d → ℝ) (A h : ℝ) {x y : ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (he : ∀ i, -h₀ ≤ err (r i) (s i))
    (hx : 0 < x) (hy : 0 < y) (he' : err x y ≤ h₀)
    (hsmall : score l (slackRows (attach N a) (extend r x)) (.inr ()) ≤ β) (v : d → ℝ) :
    v ⬝ᵥ metric l (attach N a) (extend s y) z A h *ᵥ v ≤ 4 * (v ⬝ᵥ metric l N s z A h *ᵥ v) := by
  let M := metric l N s z A h
  have hk : M.PosDef := gram_pos hl _
  have ht := deleted_dual hl N a r s z A h hr hs he hx hy he' hsmall
  have hp := mul_le_of_le_one_left (show 0 ≤ primal M v from Real.sqrt_nonneg _) ht
  have h1 := (Center.pairing hk (scaled a y) v).trans hp
  have h2 := (dual_pairing hk v (scaled a y)).trans hp
  have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have heq : (primal M v)^2 = v ⬝ᵥ M *ᵥ v := Real.sq_sqrt (form_nonneg hk v)
  rw [form_attach,dotProduct_comm (scaled a y) v]
  nlinarith only [h3,heq,form_nonneg hk v]

end Feasibility.Edits
