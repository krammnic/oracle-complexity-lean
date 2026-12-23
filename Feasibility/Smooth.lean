import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Smooth cuts with an unknown optimal value

The two branches below use a supporting plane and a quadratic upper model
at one query. Both apply in arbitrary real inner product spaces. The
logarithmic estimates start with scalar bounds for the two diagonal
blocks of the regularized determinant.
-/

noncomputable section
namespace Feasibility.Smooth

open scoped RealInnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {f : X → ℝ} {y z q g x : X} {L F t A h θ δ w d : ℝ}

/-- Descent from the upper quadratic model at the query. -/
theorem descent (hL : 0 < L)
    (hu : ∀ a : X, f (q + a) ≤ f q + ⟪g, a⟫ + L / 2 * ‖a‖ ^ 2) :
    f (q - L⁻¹ • g) ≤ f q - ‖g‖ ^ 2 / (2 * L) := by
  have H := hu (-(L⁻¹ • g))
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)] at H
  rw [sub_eq_add_neg]
  refine H.trans_eq ?_
  field_simp
  ring

/-- On a cap change the interpolation fraction is legal, and the new
candidate stays below the new cap. -/
theorem cap_update (hL : 0 < L) (hw : 0 < w) (hw' : 2 * w ≤ 1)
    (hh : 0 < h) (ht : 0 < θ) (hf : ConvexOn ℝ Set.univ f) (hy : f y ≤ F)
    (hu : ∀ a : X, f (q + a) ≤ f q + ⟪g, a⟫ + L / 2 * ‖a‖ ^ 2)
    (hd : d = F - f q + ‖g‖ ^ 2 / (2 * L)) (hstep : θ * h / 2 ≤ d) :
    let Δ := w * θ * h
    let a := Δ / d
    0 < a ∧ a ≤ 2 * w ∧
      f ((1 - a) • y + a • (q - L⁻¹ • g)) ≤ F - Δ := by
  let Δ := w * θ * h
  let a := Δ / d
  let v := q - L⁻¹ • g
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hstep
  have ha : 0 < a := by unfold a Δ; positivity
  have hb : a ≤ 2 * w := by
    apply (div_le_iff₀ hdpos).2
    unfold Δ
    linarith only [mul_le_mul_of_nonneg_left hstep hw.le]
  have hc : 0 ≤ 1 - a := sub_nonneg.mpr (hb.trans hw')
  have hv : f v ≤ F - d := by
    unfold v
    linarith only [hd, descent hL hu]
  refine ⟨ha, hb, ?_⟩
  have hj := hf.2 (Set.mem_univ y) (Set.mem_univ v) hc ha.le (by ring)
  simp only [smul_eq_mul] at hj
  have hm : a * d = Δ := div_mul_cancel₀ _ hdpos.ne'
  change f ((1 - a) • y + a • v) ≤ F - Δ
  linarith only [hj, hm, mul_le_mul_of_nonneg_left hy hc,
    mul_le_mul_of_nonneg_left hv ha.le]

/-- The extra coordinate contributes a term proportional to the gradient
norm. This controls the spatial trace separately from the cap coordinate. -/
theorem split_margin (hL : 0 < L) (hh : 0 < h) (hA : 0 ≤ A)
    (hθ : θ = h / (h + A)) (G : ℝ) :
    θ * (G * Real.sqrt (A/L)) ≤ θ * h / 2 + G^2 / (2*L) := by
  have he : θ * (h + A) = h := by
    rw [hθ, div_mul_cancel₀ _ (by positivity)]
  have he' : θ ^ 2 * A ≤ θ * h := by
    have H := congrArg (fun u : ℝ => θ * u) he
    dsimp at H
    linarith only [H, mul_nonneg (sq_nonneg θ) hh.le]
  have hsq : (L * θ * Real.sqrt (A/L))^2 = L * (θ^2 * A) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hdiv : 2*L * (G^2 / (2*L)) = G^2 := mul_div_cancel₀ _ (by positivity)
  have ht := mul_le_mul_of_nonneg_left he' hL.le
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * L by positivity)
  have H := sq_nonneg (G - L * θ * Real.sqrt (A/L))
  rw [sub_sq, hsq] at H
  linarith only [H, ht, hdiv]

/-- For an insertion, the supporting plane at the query and the failed
cap test suffice to give the two simultaneous slack margins. -/
theorem insertion_margin (hL : 0 < L) (hh : 0 < h) (hA : 0 ≤ A)
    (hθ : θ = h / (h + A)) (ht : h = F - t) (hq : q = (1-θ) • y + θ • z)
    (hy : f y ≤ F) (hl : ∀ b : X, f q + ⟪g, b - q⟫ ≤ f b)
    (hcut : F - f q + ‖g‖ ^ 2 / (2*L) < θ * h / 2) :
    δ/2 + ‖g‖ * Real.sqrt (A/L) ≤ ⟪g, z - x⟫ + (f x + δ/2 - t) := by
  have hpos : 0 < θ := by rw [hθ]; positivity
  have hle : θ ≤ 1 := by
    rw [hθ]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right hA)
  have hi : ⟪g, q⟫ = (1 - θ) * ⟪g, y⟫ + θ * ⟪g, z⟫ := by
    rw [hq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hy' := (hl y).trans hy
  have hx' := hl x
  rw [inner_sub_right] at hy' hx' ⊢
  refine le_of_mul_le_mul_left ?_ hpos
  have ht' := congrArg (fun u : ℝ => θ * u) ht
  dsimp at ht'
  linarith only [ht', hi, hcut, mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr hle),
    mul_le_mul_of_nonneg_left hx' hpos.le, split_margin hL hh hA hθ ‖g‖]

variable {K n C p T : ℝ}

/-- The normalized spatial trace coefficient with the harmonic choice of
the auxiliary dimension. Here K² = LD²/δ and m = nK/(n+K). -/
theorem spatial_coefficient {D m : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hn : 0 < n) (hC : 0 < C) (hK : 0 < K)
    (hK2 : K^2 = L * D^2 / δ) (hm : m = n*K/(n+K)) (hA : A = m*δ) :
    L / ((C / (D^2/n + A/L)) * A) = (1 + K/n + (K/n)^2) / C := by
  have hmpos : 0 < m := by rw [hm]; positivity
  have hApos : 0 < A := by rw [hA]; positivity
  have hx : L * D^2 = K^2 * δ := ((eq_div_iff hδ.ne').mp hK2).symm
  calc
    _ = (1 + (L * D^2)/(n*A)) / C := by field_simp; ring
    _ = _ := by
      rw [hx, hA, hm]
      field_simp
      ring

/-- Extract a factor from a log bound, charging the residue linearly. -/
theorem charge {u v a : ℝ} (hu : 0 ≤ u) (hv : 1 ≤ v)
    (ha : 0 < a) (hv' : a ≤ v * (1 + u)) :
    Real.log a ≤ Real.log v + u := by
  have hw := Real.log_le_log ha hv'
  rw [Real.log_mul (by linarith : v ≠ 0) (by positivity)] at hw
  linarith only [hw, Real.log_le_sub_one_of_pos (show 0 < 1 + u by positivity)]

/-- Spatial and scalar blocks together cost at most one dimension
profile, one scalar logarithm and a linear charge T/C. -/
theorem determinant_budget (hn : 0 < n) (hK : 0 ≤ K) (hC : 0 < C)
    (hp : 0 ≤ p) (hT : p ≤ T) :
    n/2 * Real.log (1 + p/(C*n) * (1 + K/n + (K/n)^2)) +
      1/2 * Real.log (1 + 4*p*K^4) ≤
    n * Real.log (1 + K/n) + 1/2 * Real.log (1+4*C*K^4) + T/C := by
  have hk : 0 ≤ K/n := by positivity
  have h1 := charge (u := p/(C*n)) (v := (1+K/n)^2)
    (a := 1 + p/(C*n)*(1+K/n+(K/n)^2))
    (by positivity) (by nlinarith) (by positivity)
    (by nlinarith [mul_nonneg (show 0 ≤ p/(C*n) by positivity) hk])
  rw [Real.log_pow] at h1
  norm_num at h1
  have h2 := charge (u := p/C) (v := 1+4*C*K^4) (a := 1+4*p*K^4)
    (by positivity) (by nlinarith [mul_nonneg hC.le (show 0 ≤ K^4 by positivity)])
    (by positivity) (by
      have hh : 4*C*K^4*(p/C) = 4*p*K^4 := by field_simp; ring
      linarith only [hh, show 0 ≤ p/C by positivity, show 0 ≤ 4*C*K^4 by positivity])
  have he : n * (p/(C*n)) = p/C := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left h1 hn.le, h2, he,
    div_le_div_of_nonneg_right hT hC.le]

/-- A profile controls both the harmonic scale and the standalone
logarithm, including when n = 1. -/
theorem profile (hn1 : 1 ≤ n) (hK : 0 < K) :
    n*K/(n+K) ≤ n * Real.log (1+K/n) ∧
    Real.log (1+K) ≤ n * Real.log (1+K/n) := by
  have hn : 0 < n := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+K/n)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have hid : (1+K/n)⁻¹ = 1 - K/(n+K) := by field_simp
  have h1 : K/(n+K) ≤ Real.log (1+K/n) := by linarith only [h, hid]
  constructor
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1 hn.le
  · have hh := Real.log_le_sub_one_of_pos (show 0 < (1+K)/(1+K/n) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hh
    have he : (1+K)/(1+K/n) - 1 = (n-1) * (K/(n+K)) := by field_simp; ring
    linarith only [hh, he, mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hn1)]

/-- Direct bound for the spatial regularizer. -/
theorem radius_charge {m : ℝ} (hn : 0 < n) (hK : 0 < K)
    (hm : m = n*K/(n+K)) :
    K^2 / (K^2/n + m) ≤ 2 * m := by
  have hmpos : 0 < m := by rw [hm]; positivity
  apply (div_le_iff₀ (by positivity : 0 < K^2/n + m)).2
  have he : 2*m*(K^2/n + m) - K^2 = (K^4 + n^2*K^2)/(n+K)^2 := by
    rw [hm]
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ (show 0 ≤ (K^4 + n^2*K^2)/(n+K)^2 by positivity))

/-- The comparison estimate for smooth minimization forces a strict
iteration cutoff. The hypothesis 'hbudget' combines the lower bound on
progress and the endpoint estimate, including one unit of centering error.
Its two log terms come from the trace and scalar bounds on the diagonal
blocks. The conclusion needs no estimate on the number of oracle calls. -/
theorem smooth_cutoff {m α : ℝ} (hn1 : 1 ≤ n) (hK : 0 < K) (hC1 : 1 ≤ C)
    (hp : 0 ≤ p) (hT : p ≤ T) (hm : m = n*K/(n+K)) (hα : α = 10/C)
    (hbudget : α*T ≤ C * (K^2 / (K^2/n + m)) / 2 + 2 +
      Real.log (2*K^2) + 2*m +
      (n/2 * Real.log (1 + p/(C*n) * (1 + K/n + (K/n)^2)) +
      1/2 * Real.log (1 + 4*p*K^4)) + 1) :
    T < 100*C/α * (1 + n*Real.log (1+K/n)) := by
  have hn : 0 < n := by linarith
  have hC : 0 < C := by linarith
  have hαpos : 0 < α := by rw [hα]; positivity
  have hB := profile hn1 hK
  rw [←hm] at hB
  have h0 : 0 ≤ n * Real.log (1+K/n) :=
    le_trans (by rw [hm]; positivity : 0 ≤ m) hB.1
  have h1 := mul_le_mul_of_nonneg_left
    ((radius_charge hn hK hm).trans (mul_le_mul_of_nonneg_left hB.1 (by norm_num))) hC.le
  have h2 := charge (u := 1) (v := (1+K)^2) (a := 2*K^2)
    (by norm_num) (by nlinarith) (by positivity) (by nlinarith)
  have h3 := charge (u := 4*C) (v := (1+K)^4) (a := 1+4*C*K^4)
    (by positivity) (by nlinarith [show 0 ≤ K^3 by positivity, show 0 ≤ K^4 by positivity]) (by positivity) (by
      have hh : K^4 ≤ (1 + K)^4 := by nlinarith [show 0 ≤ K^3 by positivity]
      have hh' : 1 ≤ (1 + K)^4 := by nlinarith [show 0 ≤ K^3 by positivity, show 0 ≤ K^4 by positivity]
      linarith only [hh', mul_le_mul_of_nonneg_left hh hC.le])
  rw [Real.log_pow] at h2 h3
  norm_num at h2 h3
  have h4 := determinant_budget hn hK.le hC hp hT
  have h5 : α*T = 10*(T/C) := by rw [hα]; ring
  have h6 : n * Real.log (1+K/n) ≤ C * (n * Real.log (1+K/n)) :=
    le_mul_of_one_le_left h0 hC1
  have h7 : α * (100*C/α * (1 + n*Real.log (1+K/n))) =
      100*C * (1 + n*Real.log (1+K/n)) := by field_simp
  refine lt_of_mul_lt_mul_left ?_ hαpos.le
  rw [h7]
  linarith only [h0, h1, h2, h3, h4, h5, h6, hC1, hB.1, hB.2, hbudget]

omit [InnerProductSpace ℝ X] in
/-- For any finite family of inserted cuts, sum the *separate* bounds
on their normalized contributions to the two diagonal blocks. -/
theorem trace_bounds {ι : Type*} [Fintype ι] {U lam : ℝ} (s : ι → ℝ) (G : ι → X)
    (hδ : 0 < δ) (hL : 0 < L) (hA : 0 < A) (hlam : 0 < lam)
    (hU : U = K^2 * δ)
    (hslack : ∀ i, δ/2 + ‖G i‖ * Real.sqrt (A/L) ≤ s i) :
    (∑ i, ‖G i‖^2 / (s i ^ 2 * lam)) ≤ (Fintype.card ι : ℝ) * (L/(lam*A)) ∧
    (∑ i, U^2 / s i ^ 2) ≤ 4 * (Fintype.card ι : ℝ) * K^4 := by
  have hs : ∀ i, δ/2 ≤ s i :=
    fun i => le_trans (le_add_of_nonneg_right (by positivity)) (hslack i)
  have hspos : ∀ i, 0 < s i := fun i => lt_of_lt_of_le (by positivity) (hs i)
  constructor
  · have hh (i : ι) : ‖G i‖^2 / (s i ^ 2 * lam) ≤ L/(lam*A) := by
      have h := pow_le_pow_left₀ (show 0 ≤ ‖G i‖ * Real.sqrt (A/L) by positivity)
        (show ‖G i‖ * Real.sqrt (A/L) ≤ s i by linarith only [hδ, hslack i]) 2
      rw [mul_pow, Real.sq_sqrt (by positivity), ←mul_div_assoc] at h
      have h' := (div_le_iff₀ hL).mp h
      have hsi := hspos i
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left h' hlam.le]
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  · have hh (i : ι) : U^2 / s i ^ 2 ≤ 4 * K^4 := by
      have h := pow_le_pow_left₀ (show 0 ≤ δ/2 by positivity) (hs i) 2
      have hsi := hspos i
      rw [hU]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ K^4 by positivity)]
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at H
    linarith only [H]

/-- At the comparison point the cap slack is at least half the target
accuracy. The logarithm and the compensating reciprocal are bounded
separately. -/
theorem cap_at_comparison {U m : ℝ} (hδ : 0 < δ) (hm : 0 ≤ m)
    (hK : 0 < K) (hU : U = K^2 * δ) (hA : A = m * δ) (hh : δ/2 ≤ h) :
    Real.log (U/h) + A/h ≤ Real.log (2*K^2) + 2*m := by
  have hpos : 0 < h := lt_of_lt_of_le (by positivity) hh
  apply add_le_add
  · apply Real.log_le_log (by rw [hU]; positivity)
    rw [hU]
    apply (div_le_iff₀ hpos).mpr
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg K)]
  · rw [hA]
    apply (div_le_iff₀ hpos).mpr
    linarith only [mul_le_mul_of_nonneg_left hh hm]

omit [InnerProductSpace ℝ X] in
/-- End-to-end scalar comparison for a smooth run. The two inputs about
the run are (i) retained row margins and (ii) an upper bound on progress
from comparison with the minimizer and the block determinant inequality.
The matrix inequality and the centering invariant are not assumed as
global axioms. The displayed progress bound is an explicit hypothesis. -/
theorem comparison_cutoff {ι : Type*} [Fintype ι] {U D lam m α : ℝ}
    (s : ι → ℝ) (G : ι → X) (hδ : 0 < δ) (hL : 0 < L)
    (hn1 : 1 ≤ n) (hK : 0 < K) (hC1 : 1 ≤ C) (hT : (Fintype.card ι : ℝ) ≤ T)
    (hm : m = n*K/(n+K)) (hα : α = 10/C) (hU : U = L*D^2)
    (hK2 : K^2 = U/δ) (hA : A = m*δ) (hlam : lam = C / (D^2/n + A/L))
    (hh : δ/2 ≤ h) (hslack : ∀ i, δ/2 + ‖G i‖ * Real.sqrt (A/L) ≤ s i)
    (hbudget : α*T ≤ lam*D^2/2 + 2 + Real.log (U/h) + A/h +
      (n/2 * Real.log (1 + (∑ i, ‖G i‖^2 / (s i ^ 2 * lam)) / n) +
      1/2 * Real.log (1 + ∑ i, U^2 / s i ^ 2)) + 1) :
    T < 100*C/α * (1 + n*Real.log (1+K/n)) := by
  have hn : 0 < n := by linarith
  have hC : 0 < C := by linarith
  have hmpos : 0 < m := by rw [hm]; positivity
  have hApos : 0 < A := by rw [hA]; positivity
  have hlampos : 0 < lam := by rw [hlam]; positivity
  have hU' : U = K^2 * δ := ((eq_div_iff hδ.ne').mp hK2).symm
  have hKD : K^2 = L * D^2 / δ := by rw [hK2, hU]
  have hcoef := spatial_coefficient hL hδ hn hC hK hKD hm hA
  rw [←hlam] at hcoef
  have hrad : lam*D^2 = C * (K^2 / (K^2/n + m)) := by
    calc
      _ = C * ((L*D^2/δ) / ((L*D^2/δ)/n + m)) := by
        rw [hlam, hA]
        field_simp
        ring
      _ = _ := by rw [←hKD]
  have hcap := cap_at_comparison hδ hmpos.le hK hU' hA hh
  have htrace := trace_bounds s G hδ hL hApos hlampos hU' hslack
  let r := (Fintype.card ι : ℝ)
  have he : (∑ i, ‖G i‖^2 / (s i ^ 2 * lam)) / n ≤
      r/(C*n) * (1 + K/n + (K/n)^2) := by
    calc
      _ ≤ r * (L/(lam*A)) / n := div_le_div_of_nonneg_right htrace.1 hn.le
      _ = _ := by rw [hcoef]; ring
  have hsp := Real.log_le_log (by positivity) (add_le_add_left he (1 : ℝ))
  have hsc := Real.log_le_log (by positivity) (add_le_add_left htrace.2 (1 : ℝ))
  unfold r at hsp
  refine smooth_cutoff hn1 hK hC1 (by positivity) hT hm hα ?_
  linarith only [hbudget, hrad, hcap, mul_le_mul_of_nonneg_left hsp hn.le, hsc]

/-- A candidate and its cap can stay fixed (including on maintenance
iterations), or be changed according to the descent branch. -/
def CandidateStep (f : X → ℝ) (L : ℝ) (y : X) (F : ℝ) (y' : X) (F' : ℝ) : Prop :=
  (y' = y ∧ F' = F) ∨
    ∃ (q g : X) (w h θ d : ℝ), 0 < w ∧ 2*w ≤ 1 ∧ 0 < h ∧ 0 < θ ∧
      (∀ a : X, f (q + a) ≤ f q + ⟪g, a⟫ + L / 2 * ‖a‖ ^ 2) ∧
      d = F - f q + ‖g‖ ^ 2 / (2 * L) ∧ θ*h/2 ≤ d ∧
      y' = (1 - w*θ*h/d) • y + (w*θ*h/d) • (q - L⁻¹ • g) ∧ F' = F - w*θ*h

/-- A retained row has witnesses at its insertion. Its slack here is
measured at the comparison point, with the original insertion shift. -/
def Retained (f : X → ℝ) (L A δ : ℝ) (x g : X) (s : ℝ) : Prop :=
  ∃ (q y z : X) (F t h θ ρ : ℝ), 0 < h ∧ θ = h/(h + A) ∧ h = F - t ∧
    q = (1-θ) • y + θ • z ∧ f y ≤ F ∧ (∀ b : X, f q + ⟪g, b - q⟫ ≤ f b) ∧
    F - f q + ‖g‖ ^ 2 / (2*L) < θ * h / 2 ∧ 0 ≤ ρ ∧
    s = ρ + ⟪g, z - x⟫ + (f x + δ/2 - t)

/-- For a finite history of candidate updates, simultaneously propagate the
cap invariant and sum a per-iteration progress bound. -/
theorem history {N : ℕ} {Y : ℕ → X} {B P : ℕ → ℝ} {α : ℝ}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hstart : f (Y 0) ≤ B 0)
    (hP : 0 ≤ P 0) (hsteps : ∀ i < N, CandidateStep f L (Y i) (B i) (Y (i+1)) (B (i+1)))
    (hgains : ∀ i < N, P i + α ≤ P (i+1)) :
    f (Y N) ≤ B N ∧ α * N ≤ P N := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, mul_zero]
    exact ⟨hstart, hP⟩
  | succ j ih =>
    obtain ⟨hy, hp⟩ := ih (fun i hi => hsteps i (Nat.lt_succ_of_lt hi))
      (fun i hi => hgains i (Nat.lt_succ_of_lt hi))
    constructor
    · rcases hsteps j (Nat.lt_succ_self j) with ⟨hy', hB'⟩ | he
      · rw [hy', hB']
        exact hy
      · obtain ⟨q, g, w, h, θ, d, hw, hw', hh, ht, hu, hd, htest, hy', hB'⟩ := he
        rw [hy', hB']
        exact (cap_update hL hw hw' hh ht hf hy hu hd htest).2.2
    · rw [Nat.cast_succ]
      linarith only [hp, hgains j (Nat.lt_succ_self j)]

/-- Accuracy for an abstract finite run. This theorem uses per-step
potential progress and an endpoint upper estimate as hypotheses.
It does not prove that the matrix implementation supplies them. The
conclusion applies to any fixed comparison point x, in particular a
minimizer. The cap branch, shifted cuts, trace bounds, and the final
iteration budget are combined here. -/
theorem accuracy_of_run {ι : Type*} [Fintype ι] {U D lam m α : ℝ}
    {N : ℕ} (Y : ℕ → X) (B P : ℕ → ℝ) (s : ι → ℝ) (G : ι → X)
    (hδ : 0 < δ) (hL : 0 < L) (hn1 : 1 ≤ n) (hK : 0 < K) (hC1 : 1 ≤ C)
    (hT : Fintype.card ι ≤ N)
    (hm : m = n*K/(n+K)) (hα : α = 10/C) (hU : U = L*D^2)
    (hK2 : K^2 = U/δ) (hA : A = m*δ) (hlam : lam = C / (D^2/n + A/L))
    (hf : ConvexOn ℝ Set.univ f) (hstart : f (Y 0) ≤ B 0) (hP : 0 ≤ P 0)
    (hsteps : ∀ i < N, CandidateStep f L (Y i) (B i) (Y (i+1)) (B (i+1)))
    (hgains : ∀ i < N, P i + α ≤ P (i+1))
    (hrows : ∀ i, Retained f L A δ x (G i) (s i))
    (hend : f x + δ < B N →
      let h := B N - (f x + δ/2)
      P N ≤ lam*D^2/2 + 2 + Real.log (U/h) + A/h +
        (n/2 * Real.log (1 + (∑ i, ‖G i‖^2 / (s i ^ 2 * lam)) / n) +
        1/2 * Real.log (1 + ∑ i, U^2 / s i ^ 2)) + 1)
    (hcount : 100*C/α * (1 + n*Real.log (1+K/n)) ≤ N) :
    f (Y N) - f x ≤ δ := by
  have hn : 0 < n := by linarith
  have hApos : 0 ≤ A := by rw [hA, hm]; positivity
  obtain ⟨hy, hp⟩ := history hL hf hstart hP hsteps hgains
  by_contra! hfail
  have hbad : f x + δ < B N := by linarith only [hy, hfail]
  have hslack (i : ι) : δ/2 + ‖G i‖ * Real.sqrt (A/L) ≤ s i := by
    obtain ⟨q, y, z, F, t, h, θ, ρ, hh, hθ, ht, hq, hy', hl, hcut, hρ, hs⟩ := hrows i
    have H := insertion_margin (x := x) (δ := δ) hL hh hApos hθ ht hq hy' hl hcut
    linarith only [hs, hρ, H]
  have hh : δ/2 ≤ B N - (f x + δ/2) := by linarith only [hbad]
  exact (not_lt_of_ge hcount) (comparison_cutoff s G hδ hL hn1 hK hC1
    (by exact_mod_cast hT) hm hα hU hK2 hA hlam hh hslack (hp.trans (hend hbad)))

end Feasibility.Smooth
