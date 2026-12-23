import Feasibility.SimulationSmooth

/-!
# Lipschitz lower bounds by a differentiable hard subclass

We retain a positive smoothing weight and choose the slope of the first
level to be G/4. The resulting smooth functions, restricted to the ball,
are admissible Lipschitz inputs. This reuses the exact adaptive simulation
without any assumption about a tie-breaking rule at a nonsmooth maximum.
-/
noncomputable section
namespace Feasibility.LipschitzLower
open Screening Screening.Cubes Disclosure.Simulation MeasureTheory Profile
open scoped RealInnerProductSpace
variable {m S k n : ℕ} {D G δ μ V₀ Q : ℝ}

theorem centered (p : Parameters m S) (θ : World m S) (s : ℕ) :
    ‖(p.data θ).c s‖ ≤ p.R := by
  refine ((p.data θ).center_radius s rfl p.hR ?_).le
  change p.R / Real.sqrt m / 64^(0:ℕ) = _
  rw [pow_zero, div_one]

theorem residual_bound (p : Parameters m S) (θ : World m S)
    (hG : (p.data θ).a 0 = G/4) (hR : p.μ * p.R ≤ G/400)
    (x : V m) : ‖(p.data θ).grad S x - p.μ • x‖ ≤ G/2 := by
  let F := p.data θ
  have ht (s : ℕ) : ‖p.μ • F.c s‖ ≤ G/400 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.hμ]
    exact (mul_le_mul_of_nonneg_left (centered p θ s) p.hμ).trans hR
  have hpos : 0 < G := by linarith only [hG, (p.data θ).apos 0]
  have hr (j : Index m S) : ‖F.rawSlope S x j - p.μ • x‖ ≤ G/2 := by
    rcases j with _|⟨s,i,t⟩
    · change ‖p.μ • (x - F.c S) - p.μ • x‖ ≤ _
      rw [smul_sub, sub_right_comm, sub_self, zero_sub, norm_neg]
      linarith only [ht S,hpos]
    have ha : F.a s ≤ G/4 := by
      change F.a 0 = G/4 at hG
      rw [← hG]
      rcases Nat.eq_zero_or_pos s.val with hs | hs
      · rw [hs]
      · apply mul_le_mul_of_nonneg_left _ F.hk.le
        linarith only [F.shrink hs, F.hr 0]
    change ‖EuclideanSpace.single i (F.a s * F.sign s i t) +
      p.μ • (x - F.c s) - p.μ • x‖ ≤ _
    rw [smul_sub, ← add_sub_assoc, sub_right_comm,
      add_sub_cancel_right]
    apply (norm_sub_le _ _).trans
    rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos (F.apos _)]
    rcases F.sign_cases s i t with hs|hs <;> rw [hs] <;> norm_num <;>
      linarith only [ha, ht s, hpos]
  have hw := (F.raw_opt S x).1
  change ‖F.grad S x - p.μ • x‖ ≤ _
  rw [F.gradient_original, gradient]
  have he : ∑ j, F.opt S x j • (F.rawSlope S x j - p.μ • x) =
      (∑ j, F.opt S x j • F.rawSlope S x j) - p.μ • x := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw.2, one_smul]
  rw [← he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j, F.opt S x j * (G/2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw.1 j)]
      exact mul_le_mul_of_nonneg_left (hr j) (hw.1 j)
    _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

theorem padded_bound (p : Parameters m S) (θ : World m S)
    (hG : (p.data θ).a 0 = G/4) (hR : p.μ * p.R ≤ G/400)
    (hd : p.μ*D ≤ G/2) (x : Data.Full m k) (hx : ‖x‖ ≤ D) :
    ‖(p.data θ).paddedGrad S k x‖ ≤ G := by
  let F := p.data θ
  have he : F.paddedGrad S k x - p.μ • x =
      Data.liftPoint k (F.grad S x.fst - p.μ • x.fst) := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext rfl ?_
    change p.μ • x.snd - p.μ • x.snd = 0
    exact sub_self _
  have hb : ‖p.μ • x‖ ≤ G/2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.hμ]
    exact (mul_le_mul_of_nonneg_left hx p.hμ).trans hd
  change ‖F.paddedGrad S k x‖ ≤ G
  have hh := norm_add_le (F.paddedGrad S k x - p.μ • x) (p.μ • x)
  rw [sub_add_cancel,he,Data.liftNorm] at hh
  have hu : ‖F.grad S x.fst - p.μ • x.fst‖ ≤ G/2 :=
    residual_bound p θ hG hR x.fst
  linarith only [hh,hb,hu]

/-- Every realization is G-Lipschitz on the original radius D ball. -/
theorem geometry (p : Parameters m S) (θ : World m S)
    (hG : (p.data θ).a 0 = G/4) (hR : p.μ * p.R ≤ G/400)
    (hd : p.μ*D ≤ G/2) (x y : Data.Full m k) (hx : ‖x‖ ≤ D) :
    (p.data θ).padded S k x - (p.data θ).padded S k y ≤ G*‖x-y‖ := by
  have h := (p.data θ).pad_support S k x y
  have he := (real_inner_le_norm ((p.data θ).paddedGrad S k x) (x-y)).trans
    (mul_le_mul_of_nonneg_right (padded_bound p θ hG hR hd x hx) (norm_nonneg _))
  rw [← neg_sub y x, inner_neg_right] at he
  rw [norm_neg, norm_sub_rev y x] at he
  have hm := (p.data θ).hμ
  linarith only [h,he,show 0 ≤ (p.data θ).μ/2 * ‖y-x‖^2 by positivity]

/-- The two inequalities for V avoid division by zero at μ=0. -/
theorem tune (hm : 0 < m) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hμ : 0 ≤ μ) (hv : 65536 ≤ V₀/m) (h₁ : V₀ ≤ (G*D/δ)^2) (h₂ : μ*δ*V₀ ≤ G^2) :
    ∃ (S : ℕ) (p : Parameters m S) (R : ℝ),
      p.μ = μ ∧ p.δ = δ ∧ p.R ≤ D ∧ p.μ * p.R ≤ G/400 ∧
      (∀ θ, (p.data θ).a 0 = G/4) ∧ 5 ≤ R ∧ 1 + V₀/m ≤ R^8 ∧
      1 ≤ S ∧ R ≤ (4096:ℝ)^S := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let R := min (Real.sqrt (V₀/m) / 32) (V₀/m / 12800)
  have he : 5 ≤ R ∧ 1 + V₀/m ≤ R^8 := nonsmooth_ratio hv le_rfl
  have hR : 0 < R := by linarith [he.1]
  obtain ⟨S,hS,hS',ht⟩ := first_failure (show 1 < R by linarith [he.1])
  let r := 32*δ*R/G
  have hr : 0 < r := by unfold r; positivity
  have hrG : G*r = 32*δ*R := mul_div_cancel₀ _ hG.ne'
  have hsize : r * Real.sqrt m ≤ D := by
    have hRt : 32 * R ≤ Real.sqrt (V₀/m) := by
      have hh : R ≤ Real.sqrt (V₀/m) / 32 := min_le_left _ _
      linarith
    have hu : 32*R*Real.sqrt m ≤ G*D/δ := by
      apply le_trans (mul_le_mul_of_nonneg_right hRt (Real.sqrt_nonneg _))
      rw [← Real.sqrt_mul (by linarith : 0 ≤ V₀/m),div_mul_cancel₀ _ hm'.ne']
      exact Real.sqrt_le_iff.mpr ⟨by positivity,h₁⟩
    apply le_of_mul_le_mul_left _ hG
    rw [← mul_assoc, hrG]
    linarith only [(le_div_iff₀ hδ).mp hu]
  have hc : 400*μ*m*r ≤ G := by
    have hb : R ≤ V₀/m / 12800 := min_le_right _ _
    have hu : R * 12800 * m ≤ V₀ :=
      (le_div_iff₀ hm').mp ((le_div_iff₀ (by norm_num : (0:ℝ)<12800)).mp hb)
    apply le_of_mul_le_mul_right _ hG
    rw [mul_assoc, mul_comm r G, hrG]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hμ hδ.le), h₂]
  let L := μ + 1024*m*G/r
  have hL : μ < L := lt_add_of_pos_right _ (by positivity)
  have hB : L - μ = 1024*m*G/r := add_sub_cancel_left _ _
  have hk : 409600 * μ * (m:ℝ)^2 ≤ L-μ := by
    rw [hB, le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left hc hm'.le]
  have hscale : (L-μ)/(4096*m)*r = G/4 := by
    rw [hB]
    field_simp
    ring
  have hb : r * Real.sqrt m / Real.sqrt m = r := mul_div_cancel_right₀ _ (by positivity)
  have hlevels (s : Fin S) :
      let t := r * Real.sqrt m / Real.sqrt m / 64^s.val
      δ < ((L-μ)/(4096*m)*t)*t/8 := by
    dsimp only
    rw [hb]
    have eq : ((L-μ)/(4096*m)*(r / 64^s.val))*(r / 64^s.val)/8 =
        δ*R / 4096^s.val := by
      rw [← mul_div_assoc ((L-μ)/(4096*m)) r, hscale]
      rw [show (4096:ℝ)^s.val = (64^s.val:ℝ)^2 by
        rw [← pow_mul, mul_comm s.val, pow_mul]; norm_num]
      field_simp
      rw [hrG]
      ring
    rw [eq, lt_div_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (ht _ s.isLt) hδ
  let p : Parameters m S := ⟨μ,L,r * Real.sqrt m,δ,hm,hμ,hL,by positivity,hk,hlevels⟩
  refine ⟨S,p,R,rfl,rfl,hsize,?_,?_,he.1,he.2,hS,hS'⟩
  · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hl : Real.sqrt m ≤ m := Real.sqrt_le_iff.mpr ⟨hm'.le, by nlinarith⟩
    change μ * (r * Real.sqrt m) ≤ G/400
    linarith only [hc, mul_le_mul_of_nonneg_left hl (mul_nonneg hμ hr.le)]
  · intro θ
    change (L-μ)/(4096*m)*(r * Real.sqrt m / Real.sqrt m / 64^(0:ℕ)) = G/4
    rw [pow_zero, div_one, hb, hscale]

end Feasibility.LipschitzLower
