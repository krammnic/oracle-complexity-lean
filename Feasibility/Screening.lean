import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Screening in the nested-cube lower bound

The first sections prove screening by mass transfer, geometric estimates,
and a general regularized simplex envelope theorem. The concrete
construction starts in the Cubes namespace. The main entry points are

* Cubes.Data.smooth_instance, which constructs the smooth family for
  every realization on the active m-dimensional Euclidean space and
  proves its minimum, strong convexity, derivative and global smoothness.
* Cubes.Data.hidden_zero and Cubes.Data.oracle_recovery, which show that
  at a stop the visible face contains a maximizer and every maximizer
  on it reproduces the exact original value and gradient.
* Cubes.Data.stopping_gap, which excludes a successful output at a stop.
* pass_eliminates_sign, which rules out both surviving signs on a pass.

The proof is pointwise. It does not sample the signs, establish the
conditional laws of a transcript, or pad the active space to dimension n.
-/

noncomputable section
namespace Feasibility.Screening

section Simplex

variable {ι : Type*} [Fintype ι]

def OnSimplex (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def score (h w p : ι → ℝ) : ℝ := ∑ i, (p i * h i - w i * (p i)^2 / 2)

def Best (h w p : ι → ℝ) : Prop :=
  OnSimplex p ∧ ∀ q, OnSimplex q → score h w q ≤ score h w p

variable {h w p : ι → ℝ}

theorem mass_le_one (hp : OnSimplex p) (j : ι) : p j ≤ 1 :=
  (Finset.single_le_sum (f := p) (fun i _ => hp.1 i)
    (Finset.mem_univ j)).trans_eq hp.2

/-- Transferring *all* the mass at a strictly screened index to its
competitor strictly improves the objective if there was any such mass. -/
theorem screened_zero (hw : ∀ i, 0 ≤ w i) (hp : Best h w p)
    {i j : ι} (hgap : h i < h j - w j) : p i = 0 := by
  classical
  by_contra hne
  have hi := lt_of_le_of_ne (hp.1.1 i) (Ne.symm hne)
  have hij : i ≠ j := by
    rintro rfl
    linarith [hw i]
  let q := fun k => p k + (if k = j then p i else 0) - (if k = i then p i else 0)
  have hq : OnSimplex q := by
    constructor
    · intro k
      by_cases hki : k = i
      · simp [q, hki, hij]
      by_cases hkj : k = j
      · simp only [q, hkj, if_true, if_neg hij.symm, sub_zero]
        exact add_nonneg (hp.1.1 _) hi.le
      simpa [q, hki, hkj] using hp.1.1 k
    · simp [q, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.1.2]
  let inc := p i * h j - w j * ((p j + p i)^2 - (p j)^2) / 2
  let dec := p i * h i - w i * (p i)^2 / 2
  have change : score h w q - score h w p = inc - dec := by
    calc
      _ = ∑ k, ((if k = j then inc else 0) - (if k = i then dec else 0)) := by
        unfold score
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hki : k = i
        · simp [q, hki, hij, dec]
        by_cases hkj : k = j
        · simp [q, hkj, hij.symm, inc]
          ring
        simp [q, hkj, hki]
      _ = _ := by simp [Finset.sum_sub_distrib]
  have hsum : p j + p i ≤ 1 := by
    simpa [q, hij.symm] using mass_le_one hq j
  have hpen := mul_le_mul_of_nonneg_left
    (show p j + p i / 2 ≤ 1 by linarith) (mul_nonneg (hw j) hi.le)
  have hopt := hp.2 q hq
  unfold inc dec at change
  linarith only [hopt, change, hpen, mul_lt_mul_of_pos_left hgap hi,
    mul_nonneg (hw i) (sq_nonneg (p i))]

/-- Every vertex supplies a lower bound, even if the maximizing vector
itself spreads mass across several indices. -/
theorem vertex_bound (hp : Best h w p) (i : ι) :
    h i - w i / 2 ≤ score h w p := by
  classical
  let q : ι → ℝ := fun k => if k = i then 1 else 0
  have hq : OnSimplex q := by
    constructor
    · intro k
      dsimp [q]
      split <;> norm_num
    · simp [q]
  have hv : score h w q = h i - w i / 2 := by
    unfold score
    rw [Finset.sum_eq_single i]
    · simp [q]
    · intro k _ hki
      simp [q, hki]
    · simp
  exact hv ▸ hp.2 q hq

end Simplex

section Geometry

/-- The factor 32/63 bounds the tail of the center increments. -/
theorem center_drift (r c : ℕ → ℝ) (hr : ∀ t, r (t+1) = r t / 64)
    (hc : ∀ t, |c (t+1) - c t| ≤ r t / 2) {s t : ℕ} (hst : s ≤ t) :
    |c t - c s| ≤ (32/63) * (r s - r t) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
    rw [hr t]
    linarith [abs_sub_le (c (t+1)) (c t) (c s), hc t]

/-- The active-coordinate quadratic part. Coordinates outside the
projection add the same scalar to every score. -/
def quad {m : ℕ} (μ : ℝ) (x c : Fin m → ℝ) : ℝ :=
  μ / 2 * ∑ i, (x i - c i)^2

theorem quad_drift {m : ℕ} {x c d : Fin m → ℝ} {μ r T : ℝ}
    (hμ : 0 ≤ μ) (hc : ∀ i, |d i - c i| ≤ r)
    (hx : ∀ i, |x i - c i| ≤ T) :
    quad μ x d ≤ quad μ x c + μ * m * r * (T+r) := by
  have hs : ∑ i, ((x i - d i)^2 - (x i - c i)^2) ≤
      ∑ _ : Fin m, 2 * r * (T+r) := by
    apply Finset.sum_le_sum
    intro i _
    have hb := hc i
    have hu := hx i
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hsq
    have hp := mul_le_mul hu hb (abs_nonneg _) ((abs_nonneg _).trans hu)
    rw [← abs_mul] at hp
    linarith [(abs_le.mp hp).1, sq_nonneg r]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin] at hs
  unfold quad
  linarith only [mul_le_mul_of_nonneg_left hs hμ]

/-- Both kinds of affine terms at a child point. The public term is
bounded simultaneously for its two orientations. -/
theorem child_linear {r u b z : ℝ} (hr : 0 < r)
    (hu : u = 1 ∨ u = -1) (hb : b ≤ 1/4) (hx : |z + r * u / 2| ≤ r/32) :
    u*z + b*r ≤ -7*r/32 ∧ |z| - r ≤ -7*r/32 ∧ |z| ≤ r := by
  have hbr := mul_le_mul_of_nonneg_right hb hr.le
  rcases hu with rfl | rfl <;>
    rcases abs_le.mp hx with ⟨hl, hh⟩ <;>
    rw [sub_le_iff_le_add, abs_le, abs_le] <;> constructor
  all_goals first | linarith | (repeat' constructor) <;> linarith

/-- At a child point the unpenalized terminal term strictly beats every
current-level term. This inequality uses only nonnegativity of the
terminal quadratic. -/
theorem earlier_screen {m : ℕ} {x c : Fin m → ℝ} {μ r a z H : ℝ}
    (hμ : 0 ≤ μ) (hr : 0 < r) (ha : 0 < a) (hscale : μ * m * r ≤ a/100)
    (hx : ∀ i, |x i - c i| ≤ r) (hz : z ≤ -7*r/32) (hH : 0 ≤ H) :
    quad μ x c + a*z < H := by
  have hs : ∑ i, (x i - c i)^2 ≤ ∑ _ : Fin m, r^2 := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hs
  unfold quad
  linarith only [mul_le_mul_of_nonneg_left hs hμ, mul_le_mul_of_nonneg_right hscale hr.le,
    mul_le_mul_of_nonneg_left hz ha.le, mul_pos ha hr, hH]

def future (H μ m r T a : ℝ) : ℝ := H + μ*m*r*(T+r) + a/64*(T+2*r)

/-- Upper bound on every future score. The terminal term takes a'
equal to zero. A signed displacement plus an offset at most r is
covered by the common bound on z. -/
theorem future_score {m : ℕ} {x c d : Fin m → ℝ} {μ r T a a' z : ℝ}
    (hμ : 0 ≤ μ) (hr : 0 < r) (hT : 0 ≤ T)
    (hc : ∀ i, |d i - c i| ≤ r) (hx : ∀ i, |x i - c i| ≤ T)
    (hi : ∃ i, z ≤ |x i - d i| + r) (ha' : 0 ≤ a') (hscale : a' ≤ a/64) :
    quad μ x d + a'*z ≤ future (quad μ x c) μ m r T a := by
  rcases hi with ⟨i, hi⟩
  have hz : z ≤ T + 2*r := by
    have hh := abs_sub_le (x i) (c i) (d i)
    rw [abs_sub_comm (c i)] at hh
    linarith [hx i, hc i]
  exact add_le_add (quad_drift hμ hc hx)
    ((mul_le_mul_of_nonneg_left hz ha').trans
      (mul_le_mul_of_nonneg_right hscale (by positivity)))

theorem public_screen {H μ m r T a w : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hscale : μ*m*r ≤ a/100) (hw : w ≤ a*r/64) (hT : 2*r ≤ T) :
    future H μ m r T a < H + a*(T-r) - w := by
  unfold future
  linarith only [hw, mul_le_mul_of_nonneg_right hscale (show 0 ≤ T+r by linarith),
    mul_le_mul_of_nonneg_left hT ha.le, mul_pos ha hr]

theorem private_screen {H μ m r T a w X : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hscale : μ*m*r ≤ a/100) (hw : w ≤ a*r/64)
    (hT : 0 ≤ T) (hnear : T ≤ 2*r) (hX : 3*r/16 ≤ X) :
    future H μ m r T a < H + a*X - w := by
  unfold future
  linarith only [hw, mul_le_mul_of_nonneg_right hscale (show 0 ≤ T+r by positivity),
    mul_le_mul_of_nonneg_left hnear ha.le, mul_pos ha hr,
    mul_le_mul_of_nonneg_left hX ha.le]

end Geometry

section Stopping

variable {ι : Type*} [Fintype ι] {h w p : ι → ℝ}

/-- If a private score reaches the stopping threshold, each later term
has zero optimizing mass. Outside the box the public score does the
screening, irrespective of how small the private score is. -/
theorem stop_masks_future {i j k : ι} {H μ m r T a X : ℝ}
    (hw : ∀ l, 0 ≤ w l) (hp : Best h w p)
    (hr : 0 < r) (ha : 0 < a) (hscale : μ*m*r ≤ a/100) (hT : 0 ≤ T)
    (hi : h i ≤ future H μ m r T a)
    (hj : H + a*(T-r) ≤ h j) (hwj : w j ≤ a*r/64)
    (hk : H + a*X ≤ h k) (hwk : w k ≤ a*r/64) (hX : 3*r/16 ≤ X) :
    p i = 0 := by
  rcases le_total (2*r) T with hfar | hnear
  · exact screened_zero hw hp
      ((hi.trans_lt (public_screen hr ha hscale hwj hfar)).trans_le
        (sub_le_sub_right hj _))
  · exact screened_zero hw hp
      ((hi.trans_lt (private_screen hr ha hscale hwk hT hnear hX)).trans_le
        (sub_le_sub_right hk _))

/-- The undisclosed terms at the visited level are also screened. -/
theorem stop_masks_hidden {i k : ι} {H a X M : ℝ}
    (hw : ∀ l, 0 ≤ w l) (hp : Best h w p) (ha : 0 < a)
    (hi : h i = H + a*X) (hk : h k = H + a*M) (hx : X < M - w k / a) :
    p i = 0 := by
  apply screened_zero hw hp (j := k)
  have hlt : w k / a < M-X := by linarith
  rw [div_lt_iff₀ ha] at hlt
  linarith only [hi, hk, hlt]

/-- At the final output query a stop is incompatible with success
whenever the minimum is zero and the prescribed gap is below a*r/8. -/
theorem stop_forces_failure {k : ι} {H a r M δ : ℝ}
    (hp : Best h w p) (hH : 0 ≤ H) (ha : 0 < a) (hr : 0 < r)
    (hk : H + a*M ≤ h k) (hw : w k ≤ a*r/64) (hM : 3*r/16 ≤ M)
    (hδ : δ < a*r/8) : δ < score h w p := by
  linarith only [hδ, hH, hk, hw, mul_pos ha hr,
    mul_le_mul_of_nonneg_left hM ha.le, vertex_bound hp k]

/-- If the visit continues, the two signs cannot both survive, even
with different allowed offsets. -/
theorem pass_eliminates_sign {r M z b c : ℝ} (hr : 0 < r)
    (hb : 3/16 ≤ b) (hc : 3/16 ≤ c) (hM : M < 3*r/16) :
    ¬ (z + b*r ≤ M ∧ -z + c*r ≤ M) := by
  rintro ⟨hp, hn⟩
  linarith only [hp, hn, hM, mul_le_mul_of_nonneg_right hb hr.le,
    mul_le_mul_of_nonneg_right hc hr.le]

end Stopping

section Variational

variable {ι : Type*} [Fintype ι] {h h' w p q : ι → ℝ}

/-- The first-order inequality follows from comparing p to a short
line segment in the simplex. No differentiability theorem is assumed. -/
theorem first_order (hp : Best h w p) (hq : OnSimplex q) :
    ∑ i, (q i - p i) * (h i - w i * p i) ≤ 0 := by
  let L := ∑ i, (q i - p i) * (h i - w i * p i)
  let A := ∑ i, w i * (q i - p i)^2 / 2
  change L ≤ 0
  by_contra! hL
  let t := L / (L + |A| + 1)
  have hD : 0 < L + |A| + 1 := by positivity
  have ht : 0 < t := div_pos hL hD
  have hsmall : t < 1 := (div_lt_one hD).mpr (by linarith [abs_nonneg A])
  have htA : t*A < L := by
    calc
      _ < t * (L + |A| + 1) := mul_lt_mul_of_pos_left (by linarith [le_abs_self A]) ht
      _ = L := div_mul_cancel₀ _ hD.ne'
  let u := fun i => (1-t) * p i + t * q i
  have hu : OnSimplex u := by
    constructor
    · exact fun i => add_nonneg (mul_nonneg (by linarith) (hp.1.1 i))
        (mul_nonneg ht.le (hq.1 i))
    · simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, hp.1.2, hq.2]
      ring
  have hd : score h w u - score h w p = t * L - t^2 * A := by
    unfold score L A
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold u
    ring
  linarith only [hd, hp.2 u hu, mul_lt_mul_of_pos_left htA ht]

/-- Add the two variational inequalities, allowing an unpenalized
terminal index and an arbitrary common offset between score tables. -/
theorem variational (hp : Best h w p) (hq : Best h' w q) (b : ℝ) :
    ∑ i, w i * (p i - q i)^2 ≤ ∑ i, (p i - q i) * (h i - h' i - b) := by
  have hzero : ∑ i, b * (p i - q i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp.1.2, hq.1.2]
    ring
  have hd : ∑ i, w i * (p i - q i)^2 - ∑ i, (p i - q i) * (h i - h' i - b) =
      (∑ i, (q i - p i) * (h i - w i * p i)) +
      (∑ i, (p i - q i) * (h' i - w i * q i)) + ∑ i, b * (p i - q i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [hd, first_order hp hq.1, first_order hq hp.1, hzero]

omit [Fintype ι] in
/-- Finite weighted Cauchy--Schwarz restricted to the active terms. -/
theorem weighted_cs {A : Finset ι} (hw : ∀ i ∈ A, 0 < w i) (x y : ι → ℝ) :
    (∑ i ∈ A, x i * y i)^2 ≤
    (∑ i ∈ A, w i * (x i)^2) * (∑ i ∈ A, (y i)^2 / w i) := by
  have h1 : ∑ i ∈ A, x i * y i =
      ∑ i ∈ A, (Real.sqrt (w i) * x i) * (y i / Real.sqrt (w i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hs := (Real.sqrt_pos_of_pos (hw i hi)).ne'
    field_simp
    ring
  have h2 : (∑ i ∈ A, w i * (x i)^2) = ∑ i ∈ A, (Real.sqrt (w i) * x i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  have h3 : (∑ i ∈ A, (y i)^2 / w i) = ∑ i ∈ A, (y i / Real.sqrt (w i))^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [div_pow, Real.sq_sqrt (hw i hi).le]
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gradient (v : ι → E) (p : ι → ℝ) : E := ∑ i, p i • v i

theorem gradient_sub_inner (v : ι → E) (p q : ι → ℝ) (u : E) :
    ⟪gradient v p - gradient v q, u⟫_ℝ = ∑ i, (p i - q i) * ⟪v i,u⟫_ℝ := by
  simp only [gradient, inner_sub_left, sum_inner, real_inner_smul_left, sub_mul,
    Finset.sum_sub_distrib]

/-- At two points whose maximizing coefficients vanish off a common
active set (except for the zero terminal slope), a directional energy
estimate implies Lipschitz continuity of the aggregate residual slope. -/
theorem gradient_lipschitz {x y : E} {v : ι → E} {A : Finset ι} {b C : ℝ}
    (hp : Best h w p) (hq : Best h' w q) (hw : ∀ i, 0 ≤ w i)
    (hpos : ∀ i ∈ A, 0 < w i) (hout : ∀ i ∉ A, p i = q i ∨ v i = 0)
    (hscore : ∀ i, h i - h' i - b = ⟪v i,x-y⟫_ℝ)
    (hC : 0 ≤ C) (henergy : ∀ u : E, ∑ i ∈ A, ⟪v i,u⟫_ℝ^2 / w i ≤ C * ‖u‖^2) :
    ‖gradient v p - gradient v q‖ ≤ C * ‖x-y‖ := by
  let g := gradient v p - gradient v q
  have hvi : ∑ i ∈ A, w i * (p i - q i)^2 ≤ ‖g‖ * ‖x-y‖ := by
    calc
      _ ≤ ∑ i, w i * (p i - q i)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))
      _ ≤ _ := variational hp hq b
      _ = ⟪g, x-y⟫_ℝ := by simp only [g, gradient_sub_inner, hscore]
      _ ≤ _ := real_inner_le_norm _ _
  have hid : ‖g‖^2 = ∑ i ∈ A, (p i - q i) * ⟪v i,g⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, show ⟪g,g⟫_ℝ =
      ∑ i, (p i - q i) * ⟪v i,g⟫_ℝ from gradient_sub_inner v p q g]
    symm
    apply Finset.sum_subset (Finset.subset_univ A)
    intro i _ hi
    rcases hout i hi with he | he <;> simp [he]
  have hs : (‖g‖^2)^2 ≤ (‖g‖ * ‖x-y‖) * (C * ‖g‖^2) := by
    calc
      _ = _ := congrArg (fun z : ℝ => z^2) hid
      _ ≤ _ := weighted_cs hpos (fun i => p i - q i) (fun i => ⟪v i,g⟫_ℝ)
      _ ≤ _ := mul_le_mul hvi (henergy g)
        (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i)) (by positivity)
  change ‖g‖ ≤ C * ‖x-y‖
  by_cases hg : g = 0
  · rw [hg, norm_zero]
    positivity
  have ht := pow_pos (norm_pos_iff.mpr hg) 3
  apply le_of_mul_le_mul_left _ ht
  linarith only [hs]

end Variational

section Smooth
open scoped InnerProductSpace Topology unitInterval
open Filter

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Passing from a constant local bound to the same global bound
via a finite subdivision of each line segment. -/
theorem local_to_global {G : E → E} {C : ℝ}
    (h : ∀ x, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, ‖G y - G z‖ ≤ C * ‖y-z‖) (x y : E) :
    ‖G x - G y‖ ≤ C * ‖x-y‖ := by
  choose U hopen hmem hlocal using h
  let l : I → E := fun t => (t : ℝ) • (x-y) + y
  have hl : Continuous l := (continuous_subtype_val.smul continuous_const).add continuous_const
  have hcov : Set.univ ⊆ ⋃ z, l ⁻¹' U z :=
    fun t _ => Set.mem_iUnion.mpr ⟨l t, hmem (l t)⟩
  obtain ⟨t, hzero, hm, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun z => (hopen z).preimage hl) hcov
  have haux : ∀ n : ℕ, ‖G (l (t n)) - G y‖ ≤ C * ((t n : ℝ) * ‖x-y‖) := by
    intro n
    induction n with
    | zero => simp [hzero, l]
    | succ n ih =>
      obtain ⟨z, hz⟩ := hsub n
      have hmn := hm (Nat.le_succ n)
      have hs := hlocal z (l (t (n+1))) (hz (Set.right_mem_Icc.mpr hmn))
        (l (t n)) (hz (Set.left_mem_Icc.mpr hmn))
      have he : ‖l (t (n+1)) - l (t n)‖ =
          ((t (n+1) : ℝ) - (t n : ℝ)) * ‖x-y‖ := by
        dsimp only [l]
        rw [add_sub_add_right_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (show (t n : ℝ) ≤ (t (n+1) : ℝ) from hmn))]
      rw [he] at hs
      have hd := dist_triangle (G (l (t (n+1)))) (G (l (t n))) (G y)
      simp only [dist_eq_norm] at hd
      linarith only [ih, hs, hd]
  simpa [hN N le_rfl, l] using haux N

variable {w : ι → ℝ} {v : ι → E} {s p : E → ι → ℝ} {C : ℝ}

/-- Only a pointwise screening certificate is required. Strict gaps
persist near the query. A zero residual slope needs no weight bound. -/
def Certificate (w : ι → ℝ) (v : ι → E) (s : E → ι → ℝ) (C : ℝ) (x : E) : Prop :=
  ∃ A : Finset ι, (∀ i ∈ A, 0 < w i) ∧
    (∀ i ∉ A, v i = 0 ∨ ∃ j, s x i < s x j - w j) ∧
    (∀ u : E, ∑ i ∈ A, ⟪v i,u⟫_ℝ^2 / w i ≤ C * ‖u‖^2)

theorem smooth_gradient (hp : ∀ x, Best (s x) w (p x))
    (hw : ∀ i, 0 ≤ w i) (hC : 0 ≤ C)
    (hs : ∀ x y i, s x i - s y i = ⟪v i,x-y⟫_ℝ)
    (hcert : ∀ x, Certificate w v s C x) (x y : E) :
    ‖gradient v (p x) - gradient v (p y)‖ ≤ C * ‖x-y‖ := by
  apply local_to_global (G := fun z => gradient v (p z)) _ x y
  intro z
  obtain ⟨A, hpos, hout, henergy⟩ := hcert z
  have hcont (i : ι) : Continuous (fun t => s t i) := by
    have he : (fun t => s t i) = fun t => ⟪v i,t⟫_ℝ + s 0 i := by
      ext t
      simpa only [sub_zero] using sub_eq_iff_eq_add.mp (hs t 0 i)
    rw [he]
    exact (continuous_const.inner continuous_id).add continuous_const
  have hn : ∀ᶠ t in 𝓝 z, ∀ i ∉ A, v i = 0 ∨ p t i = 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases h : i ∈ A
    · exact Eventually.of_forall (fun _ hi => (hi h).elim)
    rcases hout i h with hz | ⟨j, hj⟩
    · exact Eventually.of_forall (fun _ _ => Or.inl hz)
    have hgap : ∀ᶠ t in 𝓝 z, s t i < s t j - w j :=
      (isOpen_lt (hcont i) ((hcont j).sub continuous_const)).mem_nhds hj
    exact hgap.mono fun t ht _ => Or.inr (screened_zero hw (hp t) ht)
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp hn
  refine ⟨U, ho, hz, ?_⟩
  intro a ha b hb
  apply gradient_lipschitz (b := 0) (hp a) (hp b) hw hpos _ _ hC henergy
  · intro i hi
    have h1 : v i = 0 ∨ p a i = 0 := hU ha i hi
    have h2 : v i = 0 ∨ p b i = 0 := hU hb i hi
    rcases h1 with he | he
    · exact Or.inr he
    rcases h2 with hf | hf
    · exact Or.inr hf
    exact Or.inl (he.trans hf.symm)
  · intro i
    rw [sub_zero, hs]

/-- The selected aggregate slope is a supporting hyperplane. -/
theorem support_bound (hp : ∀ x, Best (s x) w (p x))
    (hs : ∀ x y i, s x i - s y i = ⟪v i,x-y⟫_ℝ) (x y : E) :
    ⟪gradient v (p x), y-x⟫_ℝ ≤ score (s y) w (p y) - score (s x) w (p x) := by
  calc
    _ = score (s y) w (p x) - score (s x) w (p x) := by
      unfold gradient score
      rw [sum_inner, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_left, ← hs]
      ring
    _ ≤ _ := sub_le_sub_right ((hp y).2 (p x) (hp x).1) _

/-- Global Fréchet differentiability of the residual simplex envelope.
The proof also works at ties. There is no assumed differentiability,
continuity, or uniqueness of the chosen maximizing vector. -/
theorem smooth_envelope (hp : ∀ x, Best (s x) w (p x))
    (hw : ∀ i, 0 ≤ w i) (hC : 0 ≤ C)
    (hs : ∀ x y i, s x i - s y i = ⟪v i,x-y⟫_ℝ)
    (hcert : ∀ x, Certificate w v s C x) (x : E) :
    HasFDerivAt (fun z => score (s z) w (p z)) (innerSL ℝ (gradient v (p x))) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε / (C+1), by positivity, ?_⟩
  intro z hz
  rw [dist_zero_right, lt_div_iff₀ (by positivity : 0 < C+1)] at hz
  change ‖score (s (x+z)) w (p (x+z)) - score (s x) w (p x) -
    ⟪gradient v (p x),z⟫_ℝ‖ ≤ ε * ‖z‖
  have hl := support_bound hp hs x (x+z)
  have hu := support_bound hp hs (x+z) x
  rw [add_sub_cancel_left] at hl
  rw [show x - (x+z) = -z by abel, inner_neg_right] at hu
  have hg := smooth_gradient hp hw hC hs hcert (x+z) x
  rw [add_sub_cancel_left] at hg
  have hb : ‖gradient v (p (x+z)) - gradient v (p x)‖ ≤ ε := by
    linarith only [hg, hz, norm_nonneg z]
  have hi := (real_inner_le_norm (gradient v (p (x+z)) - gradient v (p x)) z).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg z))
  rw [inner_sub_left] at hi
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hu, hi]

end Smooth

/-- Existence by compactness, including zero weights. -/
theorem exists_best {ι : Type*} [Fintype ι] [Nonempty ι] (h w : ι → ℝ) :
    ∃ p, Best h w p := by
  classical
  let S : Set (ι → ℝ) := {p | OnSimplex p}
  have he : S = Set.Icc (0 : ι → ℝ) 1 ∩ {p | ∑ i, p i = 1} := by
    ext p
    exact ⟨fun hp => ⟨⟨hp.1, mass_le_one hp⟩, hp.2⟩,
      fun hp => ⟨hp.1.1, hp.2⟩⟩
  have hc : IsCompact S := by
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_eq (continuous_finset_sum _ (fun i _ =>
      continuous_apply i)) continuous_const)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hn : S.Nonempty := by
    refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
    · intro j
      dsimp only
      split <;> norm_num
    · simp
  have hs : Continuous (score h w) := by
    unfold score
    exact continuous_finset_sum _ fun j _ =>
      ((continuous_apply j).mul continuous_const).sub
        ((continuous_const.mul ((continuous_apply j).pow 2)).div_const _)
  obtain ⟨p,hp,ho⟩ := hc.exists_isMaxOn hn hs.continuousOn
  exact ⟨p, hp, fun q hq => ho hq⟩

namespace Cubes
open scoped InnerProductSpace

abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Index (m S : ℕ) := Option (Fin S × Fin m × Fin 3)

/-- A realization of the signs and offsets. B is L minus μ.
The scale k is the coefficient called λ in the manuscript. -/
structure Data (m : ℕ) where
  μ : ℝ
  B : ℝ
  k : ℝ
  r : ℕ → ℝ
  u : ℕ → Fin m → ℝ
  b : ℕ → Fin m → ℝ
  c : ℕ → V m
  mpos : 0 < m
  hμ : 0 ≤ μ
  hB : 0 < B
  hk : 0 < k
  scale : 100 * μ * m ≤ k
  tuning : 4096 * k * m = B
  hr : ∀ s, 0 < r s
  shrinks : ∀ s, r (s+1) = r s / 64
  signs : ∀ s i, u s i = 1 ∨ u s i = -1
  offsets : ∀ s i, b s i ∈ Set.Icc (3/16) (1/4)
  moves : ∀ s i, c (s+1) i = c s i - r s * u s i / 2

namespace Data
variable {m : ℕ} (D : Data m)

def a (s : ℕ) := D.k * D.r s

def weight (s : ℕ) := 64 * (D.a s)^2 / D.B

def sign (s : ℕ) (i : Fin m) (t : Fin 3) : ℝ :=
  if t = 0 then D.u s i else if t = 1 then 1 else -1

def offset (s : ℕ) (i : Fin m) (t : Fin 3) : ℝ :=
  if t = 0 then D.b s i else -1

def linear (x : V m) (s : ℕ) (i : Fin m) (t : Fin 3) : ℝ :=
  D.sign s i t * (x i - D.c s i) + D.offset s i t * D.r s

def H (x : V m) (s : ℕ) := D.μ/2 * ‖x - D.c s‖^2

def raw (S : ℕ) (x : V m) : Index m S → ℝ
  | none => D.H x S
  | some (s,i,t) => D.H x s + D.a s * D.linear x s i t

def residual (S : ℕ) (x : V m) (j : Index m S) := D.raw S x j - D.H x S

def slope (S : ℕ) : Index m S → V m
  | none => 0
  | some (s,i,t) => EuclideanSpace.single i (D.a s * D.sign s i t) +
      D.μ • (D.c S - D.c s)

def W (S : ℕ) : Index m S → ℝ
  | none => 0
  | some (s,_,_) => D.weight s

theorem affine (S : ℕ) (x y : V m) (j : Index m S) :
    D.residual S x j - D.residual S y j = ⟪D.slope S j,x-y⟫_ℝ := by
  rcases j with _ | ⟨s,i,t⟩
  · simp [residual, raw, slope]
  simp only [residual, raw, H, linear, slope, norm_sub_sq_real,
    inner_add_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
    star_trivial, PiLp.sub_apply, real_inner_smul_left, inner_sub_left,
    inner_sub_right, real_inner_comm (D.c S) x, real_inner_comm (D.c S) y,
    real_inner_comm (D.c s) x, real_inner_comm (D.c s) y]
  ring

theorem hquad (x : V m) (s : ℕ) :
    D.H x s = quad D.μ x (D.c s) := by
  simp only [H, quad, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]

theorem apos (s : ℕ) : 0 < D.a s := mul_pos D.hk (D.hr _)

theorem wpos (s : ℕ) : 0 < D.weight s :=
  div_pos (mul_pos (by norm_num) (pow_pos (D.apos s) 2)) D.hB

theorem wnonneg (S : ℕ) (j : Index m S) : 0 ≤ D.W S j := by
  rcases j with _ | ⟨s,i,t⟩
  · exact le_rfl
  · exact (D.wpos s).le

/-- Actual size of the disclosure band used by the simulator. -/
theorem band (s : ℕ) : D.weight s / D.a s = D.r s / (64*m) := by
  have ha := D.apos s
  have hm : 0 < (m : ℝ) := by exact_mod_cast D.mpos
  have hk := D.hk
  have hr := D.hr s
  unfold weight
  rw [← D.tuning]
  unfold a
  field_simp
  ring

theorem wbound (s : ℕ) : D.weight s ≤ D.a s * D.r s / 64 := by
  unfold weight
  rw [div_le_iff₀ D.hB, ← D.tuning]
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast D.mpos
  unfold a
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (D.k * D.r s))]

theorem scale_bound (s : ℕ) : D.μ*m*D.r s ≤ D.a s / 100 := by
  unfold a
  linarith only [mul_le_mul_of_nonneg_right D.scale (D.hr s).le]

theorem displacement {s t : ℕ} (hst : s ≤ t) (i : Fin m) :
    |D.c t i - D.c s i| ≤ (32/63)*(D.r s - D.r t) := by
  apply center_drift D.r (fun j => D.c j i) D.shrinks _ hst
  intro j
  dsimp only
  rw [D.moves, abs_le]
  rcases D.signs j i with hj | hj <;> rw [hj] <;> constructor <;> linarith [D.hr j]

theorem move_bound {s t : ℕ} (hst : s ≤ t) (i : Fin m) :
    |D.c t i - D.c s i| ≤ D.r s := by
  linarith only [D.displacement hst i, D.hr s, D.hr t]

theorem shrink {s t : ℕ} (hst : s < t) : D.r t ≤ D.r s / 64 := by
  have h := D.displacement (show s+1 ≤ t from hst) ⟨0,D.mpos⟩
  rw [D.shrinks] at h
  linarith only [h, abs_nonneg (D.c t ⟨0,D.mpos⟩ - D.c (s+1) ⟨0,D.mpos⟩)]

theorem sign_cases (s : ℕ) (i : Fin m) (t : Fin 3) :
    D.sign s i t = 1 ∨ D.sign s i t = -1 := by
  unfold sign
  split
  · exact D.signs s i
  · split <;> simp

theorem linear_upper (x : V m) (s : ℕ) (i : Fin m) (t : Fin 3) :
    D.linear x s i t ≤ |x i - D.c s i| + D.r s := by
  have hb : D.offset s i t ≤ 1 := by
    unfold offset
    split
    · linarith [(D.offsets s i).2]
    · norm_num
  have hd := mul_le_mul_of_nonneg_right hb (D.hr s).le
  unfold linear
  rcases D.sign_cases s i t with he | he <;> rw [he] <;>
    linarith [le_abs_self (x i - D.c s i), neg_le_abs (x i - D.c s i)]

theorem earlier {x : V m} {s : ℕ} (hnear : ∀ i, |x i-D.c (s+1) i| ≤ 2*D.r (s+1))
    (i : Fin m) (t : Fin 3) (S : ℕ) :
    D.H x s + D.a s * D.linear x s i t < D.H x S := by
  have hall (j : Fin m) := child_linear (D.hr s) (D.signs s j) (D.offsets s j).2
    (z := x j - D.c s j) (by
      have hh := hnear j
      rw [D.moves, D.shrinks] at hh
      convert hh using 1 <;> ring_nf)
  have hz : D.linear x s i t ≤ -7 * D.r s / 32 := by
    by_cases h : t = 0
    · simpa [linear, sign, offset, h] using (hall i).1
    unfold linear
    have ho : D.offset s i t = -1 := by simp [offset, h]
    rw [ho]
    rcases D.sign_cases s i t with he | he <;> rw [he] <;>
      linarith only [(hall i).2.1, le_abs_self (x i - D.c s i), neg_le_abs (x i - D.c s i)]
  rw [D.hquad x s]
  apply earlier_screen D.hμ (D.hr s) (D.apos s) (D.scale_bound s)
    (fun j => (hall j).2.2) hz
  exact mul_nonneg (div_nonneg D.hμ (by norm_num)) (sq_nonneg _)

/-- A score in a later level is strictly dominated by one of the
two public orientations at the first box exit. -/
theorem later {S : ℕ} {x : V m} {s t : Fin S} (hst : s.val < t.val)
    (hfar : ∃ i, 2 * D.r s ≤ |x i - D.c s i|) (i : Fin m) (j : Fin 3) :
    ∃ k, D.residual S x (some (t,i,j)) < D.residual S x k - D.W S k := by
  obtain ⟨i₀,h₀⟩ := hfar
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun k => |x k - D.c s k|) ⟨i₀, Finset.mem_univ _⟩
  let T := |x l - D.c s l|
  have hT : 2 * D.r s ≤ T := h₀.trans (hl _ (Finset.mem_univ _))
  have hlin : ∃ z, D.linear x s l z = T - D.r s := by
    rcases le_total 0 (x l - D.c s l) with hp | hn
    · exact ⟨1, by simp [linear, sign, offset, T, abs_of_nonneg hp, sub_eq_add_neg]⟩
    · exact ⟨2, by simp [linear, sign, offset, T, abs_of_nonpos hn, sub_eq_add_neg]⟩
  obtain ⟨z,hz⟩ := hlin
  have he : D.a t ≤ D.a s / 64 := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left (D.shrink hst) D.hk.le]
  have hb : D.linear x t i j ≤ |x i - D.c t i| + D.r s := by
    linarith only [D.linear_upper x t i j, D.shrink hst, D.hr s]
  have hf := future_score (x := ⇑x) (c := ⇑(D.c s)) (d := ⇑(D.c t)) (T := T)
    D.hμ (D.hr s) (abs_nonneg _) (D.move_bound hst.le) (fun u => hl u (Finset.mem_univ _))
    ⟨i,hb⟩ (D.apos t).le he
  have hg := hf.trans_lt (public_screen (D.hr s) (D.apos s) (D.scale_bound s)
    (D.wbound s) hT)
  refine ⟨some (s,l,z), ?_⟩
  simp only [residual, raw, W, hz, D.hquad]
  rw [sub_right_comm _ _ (D.weight s)]
  exact sub_lt_sub_right hg _

/-- At the final center all nonterminal scores are negative. -/
theorem terminal_gap (S : ℕ) (s : Fin S) (i : Fin m) (j : Fin 3) :
    D.raw S (D.c S) (some (s,i,j)) < 0 := by
  have he := D.earlier (s := s.val) (x := D.c S) (fun k => by
    linarith only [D.move_bound (show s.val+1 ≤ S from s.isLt) k, D.hr (s.val+1)]) i j S
  rw [show D.H (D.c S) S = 0 by simp [H]] at he
  exact he

def terms {S : ℕ} (A : Finset (Fin S)) : Finset (Index m S) :=
  (A ×ˢ (Finset.univ : Finset (Fin m × Fin 3))).image some

theorem mem_terms {S : ℕ} (A : Finset (Fin S)) (s : Fin S) (i : Fin m) (j : Fin 3) :
    some (s,i,j) ∈ terms A ↔ s ∈ A := by simp [terms]

theorem few_levels (S : ℕ) (x : V m) :
    ∃ A : Finset (Fin S), A.card ≤ 2 ∧
      ∀ j ∉ terms A, D.slope S j = 0 ∨
        ∃ k, D.residual S x j < D.residual S x k - D.W S k := by
  classical
  let P := fun s : ℕ => s = S ∨ ∃ i, 2 * D.r s ≤ |x i - D.c s i|
  have hex : ∃ s, P s := ⟨S, Or.inl rfl⟩
  let l := Nat.find hex
  have hl : P l := Nat.find_spec hex
  let A := Finset.univ.filter (fun j : Fin S => j.val = l ∨ j.val + 1 = l)
  have hcard : A.card ≤ 2 := by
    apply le_trans _ (Finset.card_le_two (a := l) (b := l-1))
    apply Finset.card_le_card_of_injOn Fin.val
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h := (Finset.mem_filter.mp ha).2
      omega
    · exact fun a _ b _ hab => Fin.ext hab
  refine ⟨A,hcard,?_⟩
  rintro (_|⟨j,i,u⟩) hj
  · exact Or.inl rfl
  right
  rw [mem_terms] at hj
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  by_cases he : j.val + 1 < l
  · have hs : ¬ P (j.val+1) := Nat.find_min hex he
    have hnear (k : Fin m) : |x k-D.c (j.val+1) k| ≤ 2*D.r (j.val+1) :=
      le_of_not_ge (fun hh => hs (Or.inr ⟨k,hh⟩))
    refine ⟨none, ?_⟩
    simp only [residual, raw, W]
    linarith only [D.earlier hnear i u S]
  · have hjl : l < j.val := by omega
    rcases hl with hS | hf
    · omega
    exact D.later (s := ⟨l, hjl.trans j.isLt⟩) (t := j) hjl hf i u

theorem tail_norm {S : ℕ} (s : Fin S) :
    ‖D.c S - D.c s‖^2 ≤ m * (D.r s)^2 := by
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Real.norm_eq_abs]
  calc
    _ ≤ ∑ _ : Fin m, (D.r s)^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (abs_nonneg _) (D.move_bound s.isLt.le i) _
    _ = _ := by simp

theorem shift_energy {S : ℕ} (s : Fin S) (z : V m) :
    m * (D.μ * ⟪D.c S - D.c s,z⟫_ℝ)^2 ≤ (D.a s / 100)^2 * ‖z‖^2 := by
  have hc := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (D.c S - D.c s) z) 2
  rw [sq_abs, mul_pow] at hc
  have he := hc.trans (mul_le_mul_of_nonneg_right (D.tail_norm s) (sq_nonneg _))
  have hs : 0 ≤ D.μ*m*D.r s := mul_nonneg (mul_nonneg D.hμ (by positivity)) (D.hr _).le
  have hb := pow_le_pow_left₀ hs (D.scale_bound s) 2
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ (m : ℝ) * D.μ^2 by positivity),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖z‖)]

theorem level_energy {S : ℕ} (s : Fin S) (z : V m) :
    ∑ i : Fin m, ∑ j : Fin 3, ⟪D.slope S (some (s,i,j)), z⟫_ℝ^2 ≤
      7 * (D.a s)^2 * ‖z‖^2 := by
  let d := D.μ * ⟪D.c S - D.c s,z⟫_ℝ
  have hb (i : Fin m) (j : Fin 3) : ⟪D.slope S (some (s,i,j)), z⟫_ℝ^2 ≤
      2 * (D.a s)^2 * (z i)^2 + 2*d^2 := by
    simp only [slope, inner_add_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_trivial, real_inner_smul_left]
    unfold d
    rcases D.sign_cases s i j with he | he <;> rw [he]
    · linarith only [sq_nonneg (D.a s * z i - D.μ * ⟪D.c S - D.c s,z⟫_ℝ)]
    · linarith only [sq_nonneg (D.a s * z i + D.μ * ⟪D.c S - D.c s,z⟫_ℝ)]
  have he : ∑ i : Fin m, (z i)^2 = ‖z‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ i : Fin m, ∑ _ : Fin 3, (2 * (D.a s)^2 * (z i)^2 + 2*d^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
    _ = 6 * (D.a s)^2 * ‖z‖^2 + 6*m*d^2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_sum, Finset.sum_add_distrib, he]
      ring
    _ ≤ _ := by
      have hh : m*d^2 ≤ (D.a s / 100)^2 * ‖z‖^2 := D.shift_energy s z
      linarith only [hh, mul_nonneg (sq_nonneg (D.a s)) (sq_nonneg ‖z‖)]

theorem normalized_level {S : ℕ} (s : Fin S) (z : V m) :
    ∑ i : Fin m, ∑ j : Fin 3, ⟪D.slope S (some (s,i,j)), z⟫_ℝ^2 /
      D.W S (some (s,i,j)) ≤ 7 * D.B / 64 * ‖z‖^2 := by
  simp only [W, ← Finset.sum_div]
  rw [div_le_iff₀ (D.wpos s)]
  apply (D.level_energy s z).trans
  unfold weight
  apply le_of_eq
  field_simp [D.hB.ne']
  ring

theorem certificate (S : ℕ) (x : V m) :
    Certificate (D.W S) (D.slope S) (D.residual S) (14 * D.B / 64) x := by
  obtain ⟨A,hcard,hout⟩ := D.few_levels S x
  refine ⟨terms A,?_,hout,?_⟩
  · rintro (_|⟨s,i,j⟩) hi
    · simp [terms] at hi
    · exact D.wpos s
  intro z
  unfold terms
  rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), Finset.sum_product]
  simp only [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _s ∈ A, 7 * D.B / 64 * ‖z‖^2 :=
      Finset.sum_le_sum fun s _ => D.normalized_level s z
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (A.card : ℝ) ≤ 2 := by exact_mod_cast hcard
      have hB := D.hB
      linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ D.B * ‖z‖^2 by positivity)]

/-- The selected maximizer exists by compactness of the simplex. -/
def opt (S : ℕ) (x : V m) : Index m S → ℝ :=
  Classical.choose (exists_best (D.residual S x) (D.W S))

theorem opt_best (S : ℕ) (x : V m) : Best (D.residual S x) (D.W S) (D.opt S x) :=
  Classical.choose_spec (exists_best (D.residual S x) (D.W S))

def objective (S : ℕ) (x : V m) : ℝ :=
  score (D.residual S x) (D.W S) (D.opt S x) + D.H x S

def grad (S : ℕ) (x : V m) : V m :=
  gradient (D.slope S) (D.opt S x) + D.μ • (x-D.c S)

theorem shift (S : ℕ) (x : V m) {p : Index m S → ℝ} (hp : OnSimplex p) :
    score (D.raw S x) (D.W S) p =
      score (D.residual S x) (D.W S) p + D.H x S := by
  have he : ∑ j, p j * D.H x S = D.H x S := by
    rw [← Finset.sum_mul, hp.2, one_mul]
  apply sub_eq_iff_eq_add.mp
  rw [← he]
  unfold score
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold residual
  ring

theorem raw_opt (S : ℕ) (x : V m) : Best (D.raw S x) (D.W S) (D.opt S x) := by
  refine ⟨(D.opt_best S x).1, ?_⟩
  intro p hp
  rw [D.shift S x hp, D.shift S x (D.opt_best S x).1]
  exact add_le_add_right ((D.opt_best S x).2 p hp) _

/-- The value really is the maximum of the original penalized scores. -/
theorem objective_max (S : ℕ) (x : V m) :
    IsGreatest {a | ∃ p, OnSimplex p ∧ a = score (D.raw S x) (D.W S) p}
      (D.objective S x) := by
  have hr := D.raw_opt S x
  have he : D.objective S x = score (D.raw S x) (D.W S) (D.opt S x) :=
    (D.shift S x hr.1).symm
  refine ⟨⟨D.opt S x, hr.1, he⟩, ?_⟩
  rintro a ⟨p,hp,rfl⟩
  rw [he]
  exact hr.2 p hp

theorem lower (S : ℕ) (x : V m) : D.H x S ≤ D.objective S x := by
  unfold objective
  rw [← D.shift S x (D.opt_best S x).1]
  simpa [raw, W] using vertex_bound (D.raw_opt S x) none

theorem minimum (S : ℕ) : D.objective S (D.c S) = 0 := by
  have h := D.lower S (D.c S)
  simp only [H, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  apply le_antisymm _ h
  unfold objective
  rw [← D.shift S (D.c S) (D.opt_best S _).1]
  apply Finset.sum_nonpos
  intro j _
  have hn : D.raw S (D.c S) j ≤ 0 := by
    rcases j with _ | ⟨s,i,t⟩
    · simp [raw, H]
    · exact (D.terminal_gap S s i t).le
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos
    ((D.raw_opt S _).1.1 j) hn).trans
      (div_nonneg (mul_nonneg (D.wnonneg S j) (sq_nonneg _)) (by norm_num)))

theorem gradient_bound (S : ℕ) (x y : V m) :
    ‖D.grad S x - D.grad S y‖ ≤ (D.B + D.μ) * ‖x-y‖ := by
  have hB := D.hB
  have hl := smooth_gradient (D.opt_best S) (D.wnonneg S)
    (by positivity : 0 ≤ 14*D.B/64) (D.affine S) (D.certificate S) x y
  unfold grad
  rw [add_sub_add_comm, ← smul_sub, sub_sub_sub_cancel_right]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg D.hμ]
  linarith only [hl, mul_nonneg hB.le (norm_nonneg (x-y))]

theorem quadratic_identity (S : ℕ) (x y : V m) :
    D.H y S - D.H x S = ⟪D.μ • (x-D.c S),y-x⟫_ℝ + D.μ/2 * ‖y-x‖^2 := by
  unfold H
  rw [show y-D.c S = (x-D.c S)+(y-x) by abel,
    norm_add_sq_real, real_inner_smul_left]
  ring

theorem strong_support (S : ℕ) (x y : V m) :
    D.objective S x + ⟪D.grad S x,y-x⟫_ℝ + D.μ/2 * ‖y-x‖^2 ≤ D.objective S y := by
  unfold objective grad
  rw [inner_add_left]
  linarith only [support_bound (D.opt_best S) (D.affine S) x y,
    D.quadratic_identity S x y]

theorem derivative (S : ℕ) (x : V m) :
    HasFDerivAt (D.objective S) (innerSL ℝ (D.grad S x)) x := by
  have hB := D.hB
  have hres := smooth_envelope (D.opt_best S) (D.wnonneg S)
    (by positivity : 0 ≤ 14*D.B/64) (D.affine S) (D.certificate S) x
  have hquad' : HasFDerivAt (fun z => D.H z S) (innerSL ℝ (D.μ • (x-D.c S))) x := by
    have hμ := D.hμ
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε / (D.μ+1), by positivity, ?_⟩
    intro z hz
    rw [dist_zero_right, lt_div_iff₀ (by positivity : 0 < D.μ+1)] at hz
    change ‖D.H (x+z) S - D.H x S - ⟪D.μ • (x-D.c S),z⟫_ℝ‖ ≤ ε * ‖z‖
    rw [D.quadratic_identity S x (x+z), add_sub_cancel_left, add_sub_cancel_left,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have he : D.μ/2*‖z‖ ≤ ε := by
      linarith only [hz, norm_nonneg z, mul_nonneg hμ (norm_nonneg z)]
    linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg z)]
  unfold grad
  rw [map_add]
  exact hres.add hquad'

/-- A stopping private coordinate certifies failure of δ-accuracy
for the actual smooth objective. -/
theorem stopping_gap {S : ℕ} (x : V m) (s : Fin S) (i : Fin m) {δ : ℝ}
    (hi : 3*D.r s/16 ≤ D.linear x s i 0) (hδ : δ < D.a s * D.r s/8) :
    δ < D.objective S x - D.objective S (D.c S) := by
  rw [D.minimum, sub_zero, objective, ← D.shift S x (D.opt_best S x).1]
  exact stop_forces_failure (k := some (s,i,0)) (H := D.H x s)
    (D.raw_opt S x) (mul_nonneg (div_nonneg D.hμ (by norm_num)) (sq_nonneg _))
    (D.apos s) (D.hr s) le_rfl (D.wbound s) hi hδ


/-- Terms sufficient for an oracle reply at a stop. A private score in
the current level is included exactly when it is within the one-sided
band of the stopping private score. This includes any higher score
that was already known. -/
def visible {S : ℕ} (x : V m) (s : Fin S) (i : Fin m) : Index m S → Prop
  | none => False
  | some (t,j,u) => t.val < s.val ∨ (t.val = s.val ∧
      (u ≠ 0 ∨ D.linear x s i 0 - D.weight s / D.a s ≤ D.linear x t j u))

theorem hidden_zero {S : ℕ} (x : V m) (s : Fin S) (i : Fin m)
    (hi : 3*D.r s/16 ≤ D.linear x s i 0) :
    ∀ j, ¬ D.visible x s i j → D.opt S x j = 0 := by
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun k => |x k - D.c s k|) ⟨i, Finset.mem_univ _⟩
  let T := |x l - D.c s l|
  have hlin : ∃ z, D.linear x s l z = T - D.r s := by
    rcases le_total 0 (x l - D.c s l) with hp | hn
    · exact ⟨1, by simp [linear, sign, offset, T, abs_of_nonneg hp, sub_eq_add_neg]⟩
    · exact ⟨2, by simp [linear, sign, offset, T, abs_of_nonpos hn, sub_eq_add_neg]⟩
  obtain ⟨z,hz⟩ := hlin
  have hide (j : Index m S)
      (hf : D.raw S x j ≤ future (D.H x s) D.μ m (D.r s) T (D.a s)) :
      D.opt S x j = 0 := by
    exact stop_masks_future (j := some (s,l,z)) (k := some (s,i,0))
      (D.wnonneg S) (D.raw_opt S x) (D.hr s) (D.apos s) (D.scale_bound s)
      (show 0 ≤ T from abs_nonneg _) hf (by simp [raw, hz]) (D.wbound s) le_rfl
      (D.wbound s) hi
  have hc := D.move_bound (show s.val ≤ S from s.isLt.le)
  have hx : ∀ j, |x j - D.c s j| ≤ T := fun j => hl _ (Finset.mem_univ _)
  rintro (_|⟨t,j,u⟩) h
  · apply hide
    rw [raw, D.hquad, D.hquad]
    have he := quad_drift (x := fun j => x j) (c := fun j => D.c s j)
      (d := fun j => D.c S j) D.hμ hc hx
    apply he.trans
    unfold future
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (D.apos s).le (by norm_num))
      (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (D.hr s).le)))
  · rcases lt_trichotomy t.val s.val with hlt | heq | hgt
    · exact (h (Or.inl hlt)).elim
    · have hne : ¬ (u ≠ 0 ∨ D.linear x s i 0 - D.weight s / D.a s ≤ D.linear x t j u) :=
        fun he => h (Or.inr ⟨heq,he⟩)
      have hh := lt_of_not_ge (fun hh => hne (Or.inr hh))
      have ht : t = s := Fin.ext heq
      subst t
      exact stop_masks_hidden (k := some (s,i,0)) (H := D.H x s) (D.wnonneg S)
        (D.raw_opt S x) (D.apos s) rfl rfl hh
    · apply hide
      rw [raw, D.hquad, D.hquad]
      have he : D.a t ≤ D.a s / 64 := by
        unfold a
        linarith only [mul_le_mul_of_nonneg_left (D.shrink hgt) D.hk.le]
      have hb : D.linear x t j u ≤ |x j - D.c t j| + D.r s := by
        linarith only [D.linear_upper x t j u, D.shrink hgt, D.hr s]
      exact future_score D.hμ (D.hr s) (abs_nonneg _) (D.move_bound hgt.le) hx
        ⟨j,hb⟩ (D.apos t).le he

/-- Gradients of the original terms. A nonterminal term requires no
information about the final center. -/
def rawSlope (S : ℕ) (x : V m) : Index m S → V m
  | none => D.μ • (x-D.c S)
  | some (s,i,t) => EuclideanSpace.single i (D.a s * D.sign s i t) +
      D.μ • (x-D.c s)

theorem gradient_original (S : ℕ) (x : V m) :
    D.grad S x = gradient (D.rawSlope S x) (D.opt S x) := by
  have he : D.rawSlope S x = fun j => D.slope S j + D.μ • (x-D.c S) := by
    funext j
    rcases j with _ | ⟨s,i,t⟩
    · simp [rawSlope, slope]
    · simp only [rawSlope, slope, add_assoc, ← smul_add]
      rw [show D.c S - D.c s + (x-D.c S) = x-D.c s by abel]
  unfold grad gradient
  rw [he]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    (D.raw_opt S x).1.2, one_smul]

/-- At a stop, maximizing on the visible face gives the exact answer
for *every* maximizer of that restricted problem. In particular this
computes the gradient without using the hidden terminal slope. -/
theorem oracle_recovery {S : ℕ} (x : V m) (s : Fin S) (i : Fin m)
    (hi : 3*D.r s/16 ≤ D.linear x s i 0) (q : Index m S → ℝ)
    (hq : OnSimplex q) (hoff : ∀ j, ¬ D.visible x s i j → q j = 0)
    (hmax : ∀ p, OnSimplex p → (∀ j, ¬ D.visible x s i j → p j = 0) →
      score (D.raw S x) (D.W S) p ≤ score (D.raw S x) (D.W S) q) :
    D.objective S x = score (D.raw S x) (D.W S) q ∧
    D.grad S x = gradient (D.rawSlope S x) q := by
  have hp := D.raw_opt S x
  have hhide := D.hidden_zero x s i hi
  have hq' : Best (D.raw S x) (D.W S) q :=
    ⟨hq, fun p h => (hp.2 p h).trans (hmax _ hp.1 hhide)⟩
  have hv := variational hp hq' 0
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at hv
  have he : D.opt S x = q := by
    funext j
    rcases j with _ | ⟨t,l,u⟩
    · exact (hhide none id).trans (hoff none id).symm
    let j : Index m S := some (t,l,u)
    have hnonneg (k : Index m S) (_ : k ∈ Finset.univ) :
        0 ≤ D.W S k * (D.opt S x k - q k)^2 :=
      mul_nonneg (D.wnonneg S k) (sq_nonneg _)
    have hb := (Finset.single_le_sum hnonneg (Finset.mem_univ j)).trans hv
    have wh : 0 < D.W S j := D.wpos t
    by_contra hn
    have hd : D.opt S x j - q j ≠ 0 := sub_ne_zero.mpr hn
    exact (not_lt_of_ge hb) (mul_pos wh (sq_pos_of_ne_zero hd))
  rw [D.gradient_original, objective, ← D.shift S x hp.1, he]
  exact ⟨rfl,rfl⟩


theorem strong_convex (S : ℕ) :
    ConvexOn ℝ Set.univ (fun x => D.objective S x - D.μ/2 * ‖x‖^2) := by
  let f := fun x => D.objective S x - D.μ/2 * ‖x‖^2
  have hs (x y : V m) : f x + ⟪D.grad S x - D.μ • x,y-x⟫_ℝ ≤ f y := by
    have hh := D.strong_support S x y
    rw [norm_sub_sq_real, real_inner_comm x y] at hh
    unfold f
    rw [inner_sub_left, real_inner_smul_left, inner_sub_right x y x,
      real_inner_self_eq_norm_sq]
    linarith only [hh]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  let u := D.grad S z - D.μ • z
  have hzero : a * ⟪u,x-z⟫_ℝ + b * ⟪u,y-z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul,
      show a • x + b • y = z by rfl, sub_self, inner_zero_right]
  change f z ≤ a * f x + b * f y
  have hx : f z + ⟪u,x-z⟫_ℝ ≤ f x := hs z x
  have hy : f z + ⟪u,y-z⟫_ℝ ≤ f y := hs z y
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    hzero, congrArg (fun r : ℝ => r * f z) hab]

/-- Every realization stays within the initial Euclidean radius. -/
theorem center_radius (S : ℕ) (hc : D.c 0 = 0) {R : ℝ} (hR : 0 < R)
    (hr : D.r 0 = R / Real.sqrt m) : ‖D.c S‖ < R := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast D.mpos
  have hs : ‖D.c S‖^2 ≤ m * ((32/63) * D.r 0)^2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs]
    calc
      _ ≤ ∑ _ : Fin m, ((32/63) * D.r 0)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (abs_nonneg _)
        have hd := D.displacement (Nat.zero_le S) i
        rw [hc, PiLp.zero_apply, sub_zero] at hd
        linarith only [hd,D.hr S]
      _ = _ := by simp
  have he : (m : ℝ) * (D.r 0)^2 = R^2 := by
    rw [hr, div_pow, Real.sq_sqrt hm.le]
    field_simp
  apply (sq_lt_sq₀ (norm_nonneg _) hR.le).mp
  linarith only [hs, he, pow_pos hR 2]

/-- The dimension cutoff with q = sqrt(L/μ) ensures the constructor's
curvature inequality, including μ = 0 without division. -/
theorem dimension_cutoff {L μ : ℝ} (hm : 0 < m) (hμ : 0 ≤ μ)
    (h : μ * (2048 * (m : ℝ))^2 ≤ L) :
    409600 * μ * (m : ℝ)^2 ≤ L-μ := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm' 2) hμ
  linarith only [h, he, hμ]

/-- Explicit constructor from arbitrary signs and offsets. The condition
on L minus μ ensures the chosen k dominates the quadratic drift. -/
def build (hm : 0 < m) (μ L R : ℝ) (hμ : 0 ≤ μ) (hL : μ < L) (hR : 0 < R)
    (hk : 409600 * μ * (m : ℝ)^2 ≤ L-μ)
    (u b : ℕ → Fin m → ℝ) (hu : ∀ s i, u s i = 1 ∨ u s i = -1)
    (hb : ∀ s i, b s i ∈ Set.Icc (3/16) (1/4)) : Data m :=
  let r := fun s : ℕ => R / Real.sqrt m / 64^s
  let c : ℕ → V m := Nat.rec (motive := fun _ => V m) 0 (fun s z =>
    (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i => z i - r s * u s i / 2))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  { μ := μ, B := L-μ, k := (L-μ)/(4096*m)
    r := r, u := u, b := b, c := c
    mpos := hm, hμ := hμ, hB := sub_pos.mpr hL
    hk := div_pos (sub_pos.mpr hL) (by positivity)
    scale := by
      rw [le_div_iff₀ (by positivity : 0 < (4096:ℝ)*m)]
      linarith only [hk]
    tuning := by field_simp; ring
    hr := fun s => by unfold r; positivity
    shrinks := fun s => by simp only [r, pow_succ, div_div_eq_mul_div]; ring
    signs := hu, offsets := hb
    moves := fun _ _ => rfl }

/-- The instantiated smooth objective on the active m-dimensional space.
The result holds for every finite number of levels, including zero. -/
theorem smooth_instance (hm : 0 < m) (μ L R : ℝ) (hμ : 0 ≤ μ) (hL : μ < L) (hR : 0 < R)
    (hk : 409600 * μ * (m : ℝ)^2 ≤ L-μ)
    (u b : ℕ → Fin m → ℝ) (hu : ∀ s i, u s i = 1 ∨ u s i = -1)
    (hb : ∀ s i, b s i ∈ Set.Icc (3/16) (1/4)) (S : ℕ) :
    let F := build hm μ L R hμ hL hR hk u b hu hb
    ‖F.c S‖ < R ∧ F.objective S (F.c S) = 0 ∧
    (∀ x, μ/2 * ‖x-F.c S‖^2 ≤ F.objective S x) ∧
    ConvexOn ℝ Set.univ (fun x => F.objective S x - μ/2 * ‖x‖^2) ∧
    (∀ x, HasFDerivAt (F.objective S) (innerSL ℝ (F.grad S x)) x) ∧
    (∀ x y, ‖F.grad S x - F.grad S y‖ ≤ L * ‖x-y‖) := by
  intro F
  refine ⟨F.center_radius S rfl hR ?_, F.minimum S, F.lower S, F.strong_convex S,
    F.derivative S, ?_⟩
  · change R / Real.sqrt m / 64^(0:ℕ) = _
    rw [pow_zero, div_one]
  · intro x y
    have he : F.B + F.μ = L := sub_add_cancel L μ
    simpa only [he] using F.gradient_bound S x y

end Data
end Cubes
end Feasibility.Screening
