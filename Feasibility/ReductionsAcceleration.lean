import Feasibility.ReductionsIteration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Smooth minimization in the acceleration regime

The query is the gradient of a differentiable convex function with a
globally Lipschitz gradient. We derive both scalar models from these
assumptions and then analyze an explicit one-query accelerated recurrence.
No matrix routine is required when the smooth scale K is at most n.
-/

noncomputable section
namespace Feasibility.Reductions.Acceleration

open scoped RealInnerProductSpace Topology
open Set Filter Profile Iteration
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {D δ L K n A d : ℝ} {x y z g q u : X} {f : X → ℝ} {G : X → X}

/-- Directional derivative along an affine path. -/
theorem line_derivative (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (q a : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (q+s • a)) ⟪G (q+t • a), a⟫ t := by
  have h : HasDerivAt (fun s : ℝ => q+s • a) a t := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id t).smul_const a).const_add q)
  exact (hf _).comp_hasDerivAt t h

/-- Supporting inequality obtained by taking the one-sided slope at zero. -/
theorem support (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ f) (q b : X) :
    f q + ⟪G q, b-q⟫ ≤ f b := by
  have hd := (line_derivative hf q (b-q) 0).tendsto_slope_zero_right
  simp only [zero_smul, add_zero, zero_add, smul_eq_mul] at hd
  apply le_sub_iff_add_le'.mp
  apply le_of_tendsto hd
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have h := hc.2 (mem_univ q) (mem_univ b) (sub_nonneg.mpr ht.2) ht.1.le
    (by ring : 1-t+t = 1)
  have he : (1-t) • q + t • b = q+t • (b-q) := by
    rw [sub_smul, one_smul, smul_sub, sub_add_eq_add_sub, add_sub_assoc]
  rw [he, smul_eq_mul, smul_eq_mul] at h
  exact (inv_mul_le_iff₀ ht.1).mpr (by linarith only [h])

/-- The Taylor remainder is bounded in absolute value. Apply the
one-dimensional derivative comparison to the remainder along q+t a. -/
theorem remainder (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (q a : X) :
    |f (q+a) - f q - ⟪G q, a⟫| ≤ L / 2 * ‖a‖^2 := by
  let R := fun t : ℝ => f (q+t • a) - f q - t * ⟪G q, a⟫
  let R' := fun t : ℝ => ⟪G (q+t • a), a⟫ - ⟪G q, a⟫
  let B := fun t : ℝ => L / 2 * ‖a‖^2 * t^2
  let B' := fun t : ℝ => L * ‖a‖^2 * t
  have hr (t : ℝ) : HasDerivAt R (R' t) t := by
    simpa only [id_eq, one_mul] using
      (((line_derivative hf q a t).sub_const (f q)).sub
        ((hasDerivAt_id t).mul_const ⟪G q, a⟫))
  have hb (t : ℝ) : HasDerivAt B (B' t) t := by
    have h := ((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖a‖^2)
    norm_num at h
    convert h using 1
    unfold B'
    ring
  have hbound (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖R' t‖ ≤ B' t := by
    unfold R' B'
    rw [Real.norm_eq_abs, ← inner_sub_left]
    have h := mul_le_mul_of_nonneg_right (hL (q+t • a) q) (norm_nonneg a)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    exact (abs_real_inner_le_norm _ _).trans (h.trans_eq (by ring))
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := R) (f' := R') (B := B) (B' := B') (a := 0) (b := 1)
    (fun t _ => (hr t).continuousAt.continuousWithinAt)
    (fun t _ => (hr t).hasDerivWithinAt)
    (by simp [R,B]) hb hbound (right_mem_Icc.mpr zero_le_one)
  simpa only [R,B,one_smul,one_mul,one_pow,mul_one,Real.norm_eq_abs] using h

theorem upper (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (q a : X) :
    f (q+a) ≤ f q + ⟪G q,a⟫ + L / 2 * ‖a‖^2 := by
  linarith only [(le_abs_self _).trans (remainder hf hL q a)]

def mix (A d : ℝ) (y z : X) := (A+d)⁻¹ • (A • y + d • z)

/-- The weighted support terms cancel the linear part of the movement
of the second state vector. -/
theorem step_energy (hp : 0 < L) (hA : 0 ≤ A) (hd : 0 < d)
    (hd2 : d^2 ≤ (A+d)/L) (hq : q = mix A d y z)
    (hl : ∀ b : X, f q + ⟪g,b-q⟫ ≤ f b)
    (hu : ∀ a : X, f (q+a) ≤ f q + ⟪g,a⟫ + L / 2 * ‖a‖^2) (u : X) :
    (A+d) * (f (q-L⁻¹ • g) - f u) + ‖z-d • g-u‖^2/2 ≤
      A * (f y - f u) + ‖z-u‖^2/2 := by
  have he : (A+d) * ⟪g,q⟫ = A*⟪g,y⟫ + d*⟪g,z⟫ := by
    rw [hq, mix, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, mul_inv_cancel_left₀ (by positivity)]
  have hs := mul_le_mul_of_nonneg_left (Smooth.descent hp hu) (add_nonneg hA hd.le)
  have hy := mul_le_mul_of_nonneg_left (hl y) hA
  have hx := mul_le_mul_of_nonneg_left (hl u) hd.le
  rw [inner_sub_right] at hy hx
  have hh : d^2*‖g‖^2 ≤ 2*((A+d) * (‖g‖^2/(2*L))) := by
    exact (mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)).trans_eq (by ring)
  rw [sub_right_comm z, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hd,
    real_inner_smul_right, real_inner_comm g _, inner_sub_right]
  linarith only [he, hs, hy, hx, hh]

def weight (L : ℝ) (i : ℕ) := (i:ℝ)^2/(4*L)

def increment (L : ℝ) (i : ℕ) := (2*(i:ℝ)+1)/(4*L)

theorem weights (hL : 0 < L) (i : ℕ) :
    0 ≤ weight L i ∧ 0 < increment L i ∧
    weight L (i+1) = weight L i + increment L i ∧
    increment L i ^ 2 ≤ (weight L i + increment L i) / L := by
  unfold weight increment
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    ring
  · field_simp
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [sq_nonneg L, show 0 ≤ (i:ℝ)*L^2 by positivity]

/-- The iterate and the accumulated gradient point. Each step reads the
gradient once, at the mixture of the previous state vectors. -/
def run (G : X → X) (L : ℝ) (o : X) : ℕ → X × X
  | 0 => (o,o)
  | i+1 =>
    let s := run G L o i
    let d := increment L i
    let q := mix (weight L i) d s.1 s.2
    let g := G q
    (q-L⁻¹ • g, s.2-d • g)

theorem run_energy (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ f) (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hp : 0 < L) (o u : X) (N : ℕ) :
    weight L N * (f (run G L o N).1 - f u) + ‖(run G L o N).2 - u‖^2/2 ≤
      ‖o-u‖^2/2 := by
  induction N with
  | zero => simp [run, weight]
  | succ k ih =>
    obtain ⟨hA,hd,he,hd2⟩ := weights hp k
    rw [he,run]
    exact (step_energy hp hA hd hd2 rfl (support hf hc _) (upper hf hL _) u).trans ih

/-- Global accuracy without an optimal-value input. The output guarantee
is relative to any comparison point within distance D of the start. -/
theorem run_accuracy (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ f) (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hp : 0 < L) (o u : X) (hD : ‖o-u‖ ≤ D) (N : ℕ)
    (hN : 2*L*D^2 < (N:ℝ)^2*δ) :
    f (run G L o N).1 - f u ≤ δ := by
  have he := run_energy hf hc hL hp o u N
  have hh : D^2/2 < weight L N * δ := by
    rw [weight, div_mul_eq_mul_div]
    apply (lt_div_iff₀ (by positivity : 0 < 4*L)).mpr
    linarith only [hN]
  by_contra! hbad
  have hm := mul_le_mul_of_nonneg_left hbad.le (weights hp N).1
  linarith only [hh, hm, he, sq_nonneg ‖(run G L o N).2 - u‖,
    pow_le_pow_left₀ (norm_nonneg _) hD 2]

/-- With K = D√(L/δ), the recurrence uses ⌊2K⌋+1 queries. This is at
most 1+4 C_b(K) whenever K ≤ b, including b = min(n,√(L/μ)). -/
theorem smooth (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ f) (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hp : 0 < L) (hδ : 0 < δ) (o u : X) (hD : ‖o-u‖ ≤ D) :
    let K := D * Real.sqrt (L/δ)
    let N := budget (2*K)
    f (run G L o N).1 - f u ≤ δ ∧
    ∀ b : ℝ, 0 < b → K ≤ b → (N : ℝ) ≤ 1 + 4*cost b K := by
  let K := D * Real.sqrt (L/δ)
  let N := budget (2*K)
  have hd := (norm_nonneg _).trans hD
  have hk : 0 ≤ K := by unfold K; positivity
  have he : K^2*δ = L*D^2 := by
    unfold K
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hN : 2*K < (N:ℝ) := budget_gt _
  constructor
  · apply run_accuracy hf hc hL hp o u hD N
    have hh := pow_lt_pow_left₀ hN (by positivity : 0 ≤ 2*K) (by norm_num : (2:ℕ) ≠ 0)
    linarith only [he, mul_lt_mul_of_pos_right hh hδ, show 0 ≤ L*D^2 by positivity]
  · intro b hb hle
    have ht : (N:ℝ) ≤ 2*K+1 := budget_le (by positivity)
    change (N:ℝ) ≤ 1 + 4*cost b K
    linarith only [ht, (small hb hk hle).1]

end Feasibility.Reductions.Acceleration
