import Feasibility.ReductionsIteration

/-!
# Strong convexity and an explicit restarted algorithm

The growth lemma applies both to unbounded and constrained domains,
including boundary minimizers. For the strongly convex Lipschitz row we
restart the elementary method at geometrically spaced error targets. This
proves an unconditional short-profile query bound, before the transition
to a logarithmic dependence on the accuracy. The latter part of the rate
requires the dimension-sensitive solver.
-/

noncomputable section
namespace Feasibility.Reductions.Restart

open scoped RealInnerProductSpace
open Profile Iteration
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {D G δ E μ : ℝ} {x y o : X} {f : X → ℝ} {S : Set X}

/-- Growth from strong convexity on the domain. If the inequality fails,
a sufficiently short explicit displacement from the minimizer lowers
the objective, so no differentiability or limit assumption is needed. -/
theorem growth (hc : ConvexOn ℝ S (fun u => f u - μ / 2 * ‖u‖^2))
    (hx : x ∈ S) (hy : y ∈ S) (hmin : ∀ u ∈ S, f y ≤ f u) :
    μ / 2 * ‖x - y‖^2 ≤ f x - f y := by
  let A := μ / 2 * ‖x - y‖^2
  by_contra! hh
  change f x - f y < A at hh
  have hp := sub_nonneg.mpr (hmin x hx)
  have hA := hp.trans_lt hh
  let t := (A - (f x - f y))/(2*A)
  have ht : 0 < t := div_pos (sub_pos.mpr hh) (by positivity)
  have hu : 0 ≤ 1 - t := by
    refine sub_nonneg.mpr ((div_le_one (by positivity : 0 < 2*A)).mpr ?_)
    linarith only [hp, hA]
  have hlin : t + (1-t) = 1 := by ring
  have hm := hmin _ (hc.1 hx hy ht.le hu hlin)
  have hc' := hc.2 hx hy ht.le hu hlin
  simp only [smul_eq_mul] at hc'
  have hg : (1-t)*A ≤ f x - f y := by
    apply le_of_mul_le_mul_left _ ht
    unfold A
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht, abs_of_nonneg hu, real_inner_smul_left, real_inner_smul_right] at hc'
    rw [norm_sub_sq_real]
    linarith only [hm, hc']
  have he : t*(2*A) = A - (f x - f y) := div_mul_cancel₀ _ (by positivity)
  linarith only [hg, he, hh]

theorem distance (hc : ConvexOn ℝ S (fun u => f u - μ / 2 * ‖u‖^2))
    (hx : x ∈ S) (hy : y ∈ S) (hmin : ∀ u ∈ S, f y ≤ f u)
    (hμ : 0 < μ) (he : f x - f y ≤ E) : ‖x-y‖ ≤ Real.sqrt (2*E/μ) := by
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hμ).mpr
  linarith only [growth hc hx hy hmin, he]

variable {F : Oracle X}

/-- One stage starting at an arbitrary legal point. The radius budget is
independent of the unknown minimizer. -/
def stage (F : Oracle X) (D G μ δ : ℝ) (o : X) : State X :=
  minimize F D (δ/(2*G)) o (budget ((3*Real.sqrt (δ/μ))^2/(δ/(2*G))^2))

theorem stage_spec
    (hF : Exact f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D) (ho : ‖o‖ ≤ D)
    (hμ : 0 < μ) (hG : 0 < G) (hδ : 0 < δ) (ht : δ < G*D)
    (hlevel : μ*δ ≤ G^2) (hstart : μ*‖o-y‖^2 ≤ 4*δ) :
    let s := stage F D G μ δ o
    ‖s.best‖ ≤ D ∧ f s.best - f y ≤ δ ∧ (s.calls : ℝ) ≤ 38 * (G^2/(μ*δ)) := by
  let r := δ/(2*G)
  let z := (1-r/D) • y
  let b := Real.sqrt (δ/μ)
  have hD : 0 < D := pos_of_mul_pos_right (hδ.trans ht) hG.le
  have hr : 0 < r := by unfold r; positivity
  have hrD : r ≤ D := by
    apply (div_le_iff₀ (by positivity : 0 < 2*G)).mpr
    linarith only [ht, hδ]
  have he : b^2 = δ/μ := Real.sq_sqrt (by positivity)
  have hb : 0 < b := by unfold b; positivity
  have hx : ‖o-y‖ ≤ 2*b := by
    have hh : ‖o-y‖^2 ≤ (2*b)^2 := by
      rw [mul_pow, he]
      have h := (le_div_iff₀ hμ).mpr (show ‖o-y‖^2 * μ ≤ 4*δ by linarith only [hstart])
      exact h.trans_eq (by ring)
    nlinarith only [hh, hb, norm_nonneg (o-y)]
  have hs : r ≤ b := by
    have hh : r^2 ≤ b^2 := by
      rw [he]
      unfold r
      rw [div_pow]
      apply (div_le_div_iff₀ (by positivity) hμ).mpr
      linarith only [mul_le_mul_of_nonneg_left hlevel hδ.le,
        show 0 ≤ δ*G^2 by positivity]
    nlinarith only [hh, hb, hr]
  have hdist : ‖o-z‖ ≤ 3*b := by
    have hh := norm_sub_le (o-y) (z-y)
    rw [sub_sub_sub_cancel_right, norm_sub_rev z y] at hh
    have hzy : ‖y-z‖ ≤ r := (inset_ball hy hD hr.le hrD).2.1
    linarith only [hh, hzy, hx, hs]
  have hball := (near_optimal_ball hy hG hδ ht hf).2
  obtain ⟨hbest, hv, hc⟩ := minimize_ball hF hr hball ho hdist
  refine ⟨hbest, hv, hc.trans ?_⟩
  have hi : (3*b)^2 / r^2 = 36 * (G^2/(μ*δ)) := by
    rw [mul_pow, he]
    unfold r
    field_simp
    ring
  rw [hi]
  linarith only [(one_le_div (by positivity : 0 < μ*δ)).mpr hlevel]

/-- At each recursive call the target is doubled. The coarsest stage
starts at zero. The same domain radius D is always used. The pair stores
the answer and the total number of oracle calls, across all stages. -/
def phases (F : Oracle X) (D G μ : ℝ) : ℕ → ℝ → X × ℕ
  | 0, δ => let s := stage F D G μ δ 0
            (s.best, s.calls)
  | k+1, δ =>
    let p := phases F D G μ k (2*δ)
    let s := stage (fun i => F (p.2 + i)) D G μ δ p.1
    (s.best, p.2 + s.calls)

theorem phases_spec
    (hF : Exact f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u)
    (hμ : 0 < μ) (hG : 0 < G) (hcond : μ*D ≤ G/2)
    (k : ℕ) (hδ : 0 < δ)
    (hlo : 2^k * δ ≤ μ*D^2) (hhi : μ*D^2 < 2^(k+1) * δ) :
    let p := phases F D G μ k δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧ (p.2 : ℝ) ≤ 76 * (G^2/(μ*δ)) := by
  have hD := (norm_nonneg _).trans hy
  have bounds (e : ℝ) (hp : 0 < e) (h : e ≤ μ*D^2) : e < G*D ∧ μ*e ≤ G^2 := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hcond hD, h, hp]
    · have h1 : μ*D ≤ G := by linarith only [hG, hcond]
      have h2 := pow_le_pow_left₀ (mul_nonneg hμ.le hD) h1 2
      linarith only [h2, mul_le_mul_of_nonneg_left h hμ.le]
  induction k generalizing δ with
  | zero =>
    rw [pow_zero, one_mul] at hlo
    obtain ⟨ht, hl⟩ := bounds δ hδ hlo
    have hstart : μ*‖(0:X)-y‖^2 ≤ 4*δ := by
      rw [zero_sub, norm_neg]
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hμ.le
      norm_num at hhi
      linarith only [h, hhi, hδ]
    obtain ⟨hb, hv, hq⟩ := stage_spec hF hf hy
      (by simpa only [norm_zero] using hD : ‖(0:X)‖ ≤ D) hμ hG hδ ht hl hstart
    exact ⟨hb, hv, hq.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩
  | succ k ih =>
    let p := phases F D G μ k (2*δ)
    have h₁ : 2^k * (2*δ) ≤ μ*D^2 := by rwa [← mul_assoc, ← pow_succ]
    have h₂ : μ*D^2 < 2^(k+1) * (2*δ) := by rwa [← mul_assoc, ← pow_succ]
    obtain ⟨hp, hv, hq⟩ := ih (by positivity) h₁ h₂
    have hsmall : δ ≤ μ*D^2 := (le_mul_of_one_le_left hδ.le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hlo
    obtain ⟨ht, hl⟩ := bounds δ hδ hsmall
    have hstart : μ*‖p.1-y‖^2 ≤ 4*δ := by
      have hh := growth hc (x := p.1) hp (y := y) hy hmin
      change f p.1 - f y ≤ 2*δ at hv
      linarith only [hh, hv]
    let F' : Oracle X := fun i => F (p.2+i)
    have hF' : Exact f D F' := fun i u hu => hF _ u hu
    obtain ⟨hb, hv', hq'⟩ := stage_spec hF' hf hy hp hμ hG hδ ht hl hstart
    refine ⟨hb, hv', ?_⟩
    change ((p.2 + (stage F' D G μ δ p.1).calls : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    refine (add_le_add hq hq').trans_eq ?_
    ring

/-- The scale count can be chosen solely from the public constants.
In this branch the smaller argument in Table 1 is G²/(μδ). -/
theorem phases_count (hδ : 0 < δ) (hsmall : δ ≤ μ*D^2) :
    ∃ k : ℕ, 2^k * δ ≤ μ*D^2 ∧ μ*D^2 < 2^(k+1)*δ := by
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near ((one_le_div hδ).mpr hsmall)
    (by norm_num : (1:ℝ) < 2)
  exact ⟨k, (le_div_iff₀ hδ).mp hlo, (div_lt_iff₀ hδ).mp hhi⟩

/-- The strongly convex Lipschitz guarantee in the restart regime. -/
theorem strong_lipschitz
    (hF : Exact f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u)
    (hμ : 0 < μ) (hG : 0 < G) (hcond : μ*D ≤ G/2)
    (hδ : 0 < δ) (hsmall : δ ≤ μ*D^2) :
    ∃ k : ℕ, 2^k * δ ≤ μ*D^2 ∧ μ*D^2 < 2^(k+1)*δ ∧
    let p := phases F D G μ k δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧
    ∀ n : ℝ, 0 < n → G^2/(μ*δ) ≤ n →
      (p.2 : ℝ) ≤ 152 * cost n (min ((G*D/δ)^2) (G^2/(μ*δ))) := by
  obtain ⟨k, hlo, hhi⟩ := phases_count hδ hsmall
  obtain ⟨hb, hv, hq⟩ := phases_spec hF hf hy hc hmin hμ hG hcond k hδ hlo hhi
  refine ⟨k, hlo, hhi, hb, hv, ?_⟩
  intro n hn hle
  have hm : G^2/(μ*δ) ≤ (G*D/δ)^2 := by
    rw [div_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ G^2*δ)]
  rw [min_eq_right hm]
  linarith only [hq, (small hn (by positivity) hle).1]

end Feasibility.Reductions.Restart
