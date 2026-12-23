import Feasibility.EditRank

/-!
# Potential gain for insertion, deletion and a decrease of the cap

The two Gram matrices are evaluated on the actual unscaled affine rows.
All non-row contributions are kept in Endpoint.potential.
-/
noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress Endpoint
open scoped Matrix ComplexOrder

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {l : d → ℝ} {M : Matrix d d ℝ}

def err (r s : ℝ) : ℝ := Real.log r - Real.log s

def shift (M : Matrix d d ℝ) (a : d → ℝ) := Real.sqrt (quad M a / w)

def scaled (a : d → ℝ) (r : ℝ) := r⁻¹ • a

omit [Fintype d] [DecidableEq d] [Fintype ι] in
theorem slack_attach (B : Matrix ι d ℝ) (b : d → ℝ) (r : ι → ℝ) (x : ℝ) :
    slackRows (attach B b) (extend r x) = attach (slackRows B r) (scaled b x) := by
  ext i j
  cases i <;> simp [slackRows,attach,extend,scaled,div_eq_mul_inv,mul_comm]

theorem shift_pos (hM : M.PosDef) {a : d → ℝ} (ha : a ≠ 0) : 0 < shift M a :=
  Real.sqrt_pos.mpr (div_pos (quad_pos hM ha) wpos)

theorem shift_normalizes (hM : M.PosDef) {a : d → ℝ} (ha : a ≠ 0) :
    quad M (scaled a (shift M a)) = w := by
  have hp := quad_pos hM ha
  have hw := wpos
  rw [scaled,quad_scale,inv_pow,shift,Real.sq_sqrt (by positivity)]
  field_simp

theorem row_linear (u v p r s : ℝ) :
    Endpoint.row (u-v) p r s = Endpoint.row u p r s - v * err r s := by
  unfold Endpoint.row err
  ring

theorem psi_same (r : ℝ) : Endpoint.psi r r = 0 := by simp [Endpoint.psi]
theorem row_start {p : ℝ} (hp : 0 < p) (σ : ℝ) : Endpoint.row σ p p p = 0 := by
  simp [Endpoint.row,psi_same,div_self hp.ne']

/-- Exact change at the center when one row is adjoined. Its insertion
slack, reference, and current slack may all differ. -/
theorem potential_attach (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (a : d → ℝ)
    (ρ r s : ι → ℝ) (p x y Q U A h T : ℝ) :
    let R := slackRows B r
    let b := scaled a x
    let v := quad (gram l R) b
    potential l (attach B a) (extend ρ p) (extend r x) (extend s y) Q U A h T =
      potential l B ρ r s Q U A h T + Real.log (1+v)/2 -
      (∑ i, drop l R b i * err (r i) (s i)) + Endpoint.row (frac v) p x y - ζ := by
  dsimp only
  rw [potential, potential, slack_attach, volume_attach hl, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, extend, Sum.elim_inl, Sum.elim_inr,
    Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one, old_score hl, new_score hl,
    row_linear, Finset.sum_sub_distrib]
  ring

/-- Insertion at the prescribed square-root shift, with only the old
error threshold as a history hypothesis. -/
theorem insertion_gain (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) {a : d → ℝ} (ha : a ≠ 0)
    (ρ r s : ι → ℝ) (Q U A h T : ℝ) (he : ∀ i, err (r i) (s i) ≤ h₀) :
    let p := shift (gram l (slackRows B r)) a
    potential l B ρ r s Q U A h T + gain .insertion ≤
      potential l (attach B a) (extend ρ p) (extend r p) (extend s p) Q U A h T := by
  let R := slackRows B r
  let p := shift (gram l R) a
  let b := scaled a p
  have hp := shift_pos (gram_pos hl R) ha
  have hw := shift_normalizes (gram_pos hl R) ha
  have hd := drop_sum hl R b
  change _ ≤ frac (quad (gram l R) (scaled a (shift (gram l R) a))) at hd
  rw [hw] at hd
  have H := insert_old_rows (drop l R b) (fun i => err (r i) (s i))
    (drop_nonneg hl R b) hd he
  dsimp only
  rw [potential_attach hl]
  rw [hw,row_start hp]
  unfold η at H
  unfold b p R at H
  linarith only [H]

theorem one_sub_frac {p : ℝ} (hp : 0 ≤ p) : 1 - frac p = (1+p)⁻¹ := by
  unfold frac
  field_simp

/-- Deletion is read backwards from the same insertion identity. The
new tangent at the old center preserves the two non-leverage penalties. -/
theorem deletion_gain (hl : ∀ j, 0 < l j) (B : Matrix ι d ℝ) (a : d → ℝ)
    (ρ r s : ι → ℝ) (p x y Q U A h T : ℝ)
    (he : ∀ i, -h₀ ≤ err (r i) (s i)) (hy : err x y ≤ h₀)
    (hsmall : score l (slackRows (attach B a) (extend r x)) (.inr ()) ≤ β) :
    potential l (attach B a) (extend ρ p) (extend r x) (extend s y) Q U A h T +
      gain .deletion ≤ potential l B ρ r s Q U A h (T + Endpoint.row 0 p x y) := by
  let R := slackRows B r
  let b := scaled a x
  have hp := quad_nonneg (gram_pos hl R) b
  rw [slack_attach,new_score hl] at hsmall
  have hf : 0 ≤ frac (quad (gram l R) b) := by unfold frac; positivity
  have H := delete_old_rows (drop l R b) (fun i => err (r i) (s i)) hf hsmall hy
    (drop_nonneg hl R b) (drop_sum hl R b) he
  rw [one_sub_frac hp,Real.log_inv] at H
  rw [potential_attach hl]
  have hh (u : ℝ) : Endpoint.row u p x y = Endpoint.row 0 p x y + u * err x y := by unfold Endpoint.row err; ring
  rw [hh (frac _)]
  unfold potential
  unfold b R at H
  linarith only [H]

/-- At fixed coordinates, the cap edit changes just the scalar cap term. -/
theorem cap_gain (l : d → ℝ) (B : Matrix ι d ℝ) (ρ r s : ι → ℝ) (Q T : ℝ)
    {U A h : ℝ} (hU : 0 < U) (hA : 0 ≤ A) (hh : 0 < h) :
    let t := h - w*h^2/(h+A)
    0 < t ∧ potential l B ρ r s Q U A h T + gain .cap ≤
      potential l B ρ r s Q U A t T := by
  let u := w*h/(h+A)
  have hw : u*(1 + A/h) = w := by unfold u; field_simp
  have hu : 0 ≤ u := by have := wpos; unfold u; positivity
  have hur : u ≤ w := by linarith only [hw, mul_nonneg hu (div_nonneg hA hh.le)]
  have ht : 0 < 1-u := by linarith only [hur, show w < 1 by norm_num [w,c]]
  have he : h - w*h^2/(h+A) = h*(1-u) := by unfold u; field_simp; ring
  have H := (cap_edit (div_nonneg hA hh.le) hu hw).1
  dsimp only
  rw [he]
  refine ⟨mul_pos hh ht,?_⟩
  have hid : A / (h*(1-u)) = A/h*(1-u)⁻¹ := by rw [div_eq_mul_inv, mul_inv,div_eq_mul_inv]; ring
  rw [potential,potential,cap,cap,hid,Real.log_div hU.ne' hh.ne',
      Real.log_div hU.ne' (mul_pos hh ht).ne',Real.log_mul hh.ne' ht.ne',gain]
  linarith only [H]

end Feasibility.Edits
