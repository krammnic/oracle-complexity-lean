import Feasibility.Screening
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The unused coordinates of a smooth hard instance

The Euclidean sum of the active space and any spare Euclidean space
has the correct strong convexity, gradient oracle and minimizer radius.
-/
noncomputable section
namespace Feasibility.Screening.Cubes.Data
open scoped RealInnerProductSpace
variable {m : ℕ} (D : Data m) (S k : ℕ)

abbrev Full (m k : ℕ) := WithLp 2 (V m × V k)

def liftPoint (x : V m) : Full m k := (WithLp.equiv 2 _).symm (x,0)

def padded (x : Full m k) : ℝ := D.objective S x.fst + D.μ/2 * ‖x.snd‖^2

def paddedGrad (x : Full m k) : Full m k :=
  (WithLp.equiv 2 _).symm (D.grad S x.fst, D.μ • x.snd)

theorem liftNorm (x : V m) : ‖liftPoint k x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖^2 + ‖(0 : V k)‖^2 = _
  simp

theorem pad_gap (x : Full m k) :
    D.objective S x.fst - D.objective S (D.c S) ≤
      D.padded S k x - D.padded S k (liftPoint k (D.c S)) := by
  change _ ≤ (D.objective S x.fst + D.μ/2 * ‖x.snd‖^2) -
    (D.objective S (D.c S) + D.μ/2 * ‖(0 : V k)‖^2)
  have := D.hμ
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  linarith only [show 0 ≤ D.μ/2 * ‖x.snd‖^2 by positivity]

theorem pad_min (x : Full m k) : D.padded S k (liftPoint k (D.c S)) ≤ D.padded S k x := by
  have hh := D.pad_gap S k x
  rw [D.minimum] at hh
  have h := D.lower S x.fst
  have hμ := D.hμ
  have hh' : 0 ≤ D.H x.fst S := by unfold H; positivity
  linarith

theorem pad_support (x y : Full m k) :
    D.padded S k x + ⟪D.paddedGrad S k x,y-x⟫ + D.μ/2 * ‖y-x‖^2 ≤ D.padded S k y := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change D.objective S x.fst + D.μ/2 * ‖x.snd‖^2 +
    (⟪D.grad S x.fst,y.fst-x.fst⟫ + ⟪D.μ • x.snd,y.snd-x.snd⟫) +
    D.μ/2 * (‖y.fst-x.fst‖^2 + ‖y.snd-x.snd‖^2) ≤
    D.objective S y.fst + D.μ/2 * ‖y.snd‖^2
  rw [norm_sub_sq_real y.snd, real_inner_smul_left, inner_sub_right x.snd,
    real_inner_self_eq_norm_sq, real_inner_comm x.snd y.snd]
  linarith only [D.strong_support S x.fst y.fst]

theorem pad_convex :
    ConvexOn ℝ Set.univ (fun x => D.padded S k x - D.μ/2 * ‖x‖^2) := by
  have he (z : Full m k) :
      D.padded S k z - D.μ/2 * ‖z‖^2 = D.objective S z.fst - D.μ/2 * ‖z.fst‖^2 := by
    unfold padded
    rw [WithLp.prod_norm_sq_eq_of_L2]
    ring
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [he]
  exact (D.strong_convex S).2 (Set.mem_univ x.fst) (Set.mem_univ y.fst) ha hb hab

theorem pad_lipschitz (x y : Full m k) :
    ‖D.paddedGrad S k x - D.paddedGrad S k y‖ ≤ (D.B+D.μ) * ‖x-y‖ := by
  have hb := D.hB
  have hm := D.hμ
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  change ‖D.grad S x.fst - D.grad S y.fst‖^2 + ‖D.μ • x.snd - D.μ • y.snd‖^2 ≤
    (D.B+D.μ)^2 * (‖x.fst-y.fst‖^2 + ‖x.snd-y.snd‖^2)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, mul_add ((D.B+D.μ)^2)]
  apply add_le_add
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.gradient_bound S x.fst y.fst) _
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) _

theorem pad_derivative (x : Full m k) :
    HasFDerivAt (D.padded S k) (innerSL ℝ (D.paddedGrad S k x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  have hb := D.hB
  have hm := D.hμ
  refine ⟨ε / (D.B+D.μ), by positivity, ?_⟩
  intro z hz
  rw [dist_zero_right, lt_div_iff₀ (by positivity : 0 < D.B+D.μ)] at hz
  change ‖D.padded S k (x+z) - D.padded S k x - ⟪D.paddedGrad S k x,z⟫‖ ≤ ε*‖z‖
  have hs (a b : Full m k) :
      D.padded S k a + ⟪D.paddedGrad S k a,b-a⟫ ≤ D.padded S k b :=
    le_trans (le_add_of_nonneg_right (by positivity)) (D.pad_support S k a b)
  have hl := hs x (x+z)
  have hu := hs (x+z) x
  rw [add_sub_cancel_left] at hl
  rw [show x-(x+z) = -z by abel, inner_neg_right] at hu
  have hg := D.pad_lipschitz S k (x+z) x
  rw [add_sub_cancel_left] at hg
  have hg' : ‖D.paddedGrad S k (x+z)-D.paddedGrad S k x‖ ≤ ε := by linarith
  have hi := (real_inner_le_norm (D.paddedGrad S k (x+z)-D.paddedGrad S k x) z).trans
    (mul_le_mul_of_nonneg_right hg' (norm_nonneg z))
  rw [inner_sub_left] at hi
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

end Feasibility.Screening.Cubes.Data
