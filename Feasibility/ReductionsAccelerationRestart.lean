import Feasibility.ReductionsAcceleration
import Feasibility.ReductionsRestart

/-!
# Restarted acceleration for L/μ ≤ n²

When the effective dimension is the square root of the condition number,
repeated accelerated blocks attain the entire logarithmic profile. Each
block uses the recurrence from ReductionsAcceleration.
-/

noncomputable section
namespace Feasibility.Reductions.Acceleration

open scoped RealInnerProductSpace
open Set Profile Iteration

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {μ L D K δ q : ℝ} {u : X} {f : X → ℝ} {G : X → X}

theorem convex_of_shift (hc : ConvexOn ℝ univ (fun x => f x - μ / 2 * ‖x‖^2))
    (hμ : 0 < μ) : ConvexOn ℝ univ f := by
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hh := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hh ⊢
  have he : ‖a • x + b • y‖^2 =
      a*‖x‖^2+b*‖y‖^2-a*b*‖x-y‖^2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, real_inner_smul_left,
      real_inner_smul_right]
    rw [show b = 1-a by linarith only [hab]]
    ring
  rw [he] at hh
  linarith only [hh, show 0 ≤ μ*a*b*‖x-y‖^2 by positivity]

theorem block (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ (fun x => f x - μ / 2 * ‖x‖^2))
    (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hp : 0 < L) (hμ : 0 < μ) (hq : 1 ≤ q) (he : q^2 = L/μ)
    (hmin : ∀ x, f u ≤ f x) (o : X) :
    let x := (run G L o (budget (4*q))).1
    4 * (f x - f u) ≤ μ/2 * ‖o-u‖^2 ∧ 4 * ‖x-u‖^2 ≤ ‖o-u‖^2 := by
  let N := budget (4*q)
  let x := (run G L o N).1
  have hq' : 0 < q := by linarith only [hq]
  have hw : 4 ≤ weight L N * μ := by
    rw [weight, div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 4*L)).mpr
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 4*q) (budget_gt _).le 2
    have hh' : (4*q)^2 ≤ (N:ℝ)^2 := hh
    linarith only [(eq_div_iff hμ.ne').mp he, mul_le_mul_of_nonneg_right hh' hμ.le]
  have hb : 4 * (f x - f u) ≤ μ/2 * ‖o-u‖^2 := by
    have h := run_energy hf (convex_of_shift hc hμ) hL hp o u N
    have h1 := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (hmin x))
    have h2 := mul_le_mul_of_nonneg_left h hμ.le
    unfold x at h1 ⊢
    linarith only [h1,h2, show 0 ≤ μ*‖(run G L o N).2-u‖^2 by positivity]
  refine ⟨hb, ?_⟩
  have hg := Restart.growth hc (mem_univ x) (mem_univ u) (fun z _ => hmin z)
  change 4 * ‖x-u‖^2 ≤ ‖o-u‖^2
  apply le_of_mul_le_mul_left _ hμ
  linarith only [hg,hb]

def repeatBlocks (G : X → X) (L q : ℝ) (o : X) : ℕ → X
  | 0 => o
  | i+1 => (run G L (repeatBlocks G L q o i) (budget (4*q))).1

theorem repeated (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ (fun x => f x - μ / 2 * ‖x‖^2))
    (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hp : 0 < L) (hμ : 0 < μ) (hq : 1 ≤ q) (he : q^2 = L/μ)
    (hmin : ∀ x, f u ≤ f x) (o : X) (hD : ‖o-u‖ ≤ D) (i : ℕ) :
    let x := repeatBlocks G L q o (i+1)
    4^(i+1)*(f x - f u) ≤ μ/2*D^2 := by
  have hd (j : ℕ) : 4^j*‖repeatBlocks G L q o j - u‖^2 ≤ D^2 := by
    induction j with
    | zero => simpa only [repeatBlocks,pow_zero,one_mul] using
        pow_le_pow_left₀ (norm_nonneg _) hD 2
    | succ k ih =>
      rw [repeatBlocks,pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (block hf hc hL hp hμ hq he hmin (repeatBlocks G L q o k)).2
        (by positivity : (0:ℝ) ≤ 4^k)).trans ih
  have hb := (block hf hc hL hp hμ hq he hmin (repeatBlocks G L q o i)).1
  dsimp only
  rw [repeatBlocks,pow_succ,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 4^i)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hd i) hμ.le]

theorem block_budget (hq : 1 ≤ q) (hk : q ≤ K) :
    let m := budget (Real.log (K/q) / Real.log 2)
    K/q ≤ (2:ℝ)^m ∧ (m:ℝ) * budget (4*q) ≤ 20 * cost q K := by
  let m := budget (Real.log (K/q) / Real.log 2)
  have hp : 0 < q := by linarith only [hq]
  have ht := (one_le_div hp).mpr hk
  have ht' : 0 < K/q := by linarith only [ht]
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    linarith only [h]
  have h2p : 0 < Real.log 2 := by linarith only [h2]
  constructor
  · apply (Real.log_le_log_iff ht' (by positivity)).mp
    rw [Real.log_pow]
    exact ((div_lt_iff₀ h2p).mp (budget_gt _)).le
  · have hu := Real.log_nonneg ht
    have hu' := Real.log_le_log ht' (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
    have h2' := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by linarith only [ht] : 2 ≤ 1+K/q)
    have h3 : Real.log (K/q) / Real.log 2 ≤ 2*Real.log (K/q) := by
      apply (div_le_iff₀ h2p).mpr
      linarith only [mul_le_mul_of_nonneg_left h2 hu]
    have hm : (m:ℝ) ≤ 4*Real.log (1+K/q) := by
      have hh : (m:ℝ) ≤ Real.log (K/q) / Real.log 2 + 1 := budget_le (by positivity)
      linarith only [hh,h3,h2,h2',hu']
    have hn : (budget (4*q):ℝ) ≤ 5*q := by
      linarith only [budget_le (by positivity : 0 ≤ 4*q), hq]
    exact (mul_le_mul hm hn (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hm)).trans_eq
      (by unfold cost; ring)

/-- The algorithm returns its point and the exact number of gradient
steps. Both budgets depend only on the announced parameters. -/
def solve (G : X → X) (L μ D δ : ℝ) (o : X) : X × ℕ :=
  let q := Real.sqrt (L/μ)
  let K := D*Real.sqrt (L/δ)
  if K ≤ q then ((run G L o (budget (2*K))).1, budget (2*K))
  else
    let m := budget (Real.log (K/q) / Real.log 2)
    (repeatBlocks G L q o m, m * budget (4*q))

/-- The full smooth strongly convex rate in the branch √(L/μ) ≤ n.
The hypotheses use shifted convexity as in the paper. -/
theorem strong (hf : ∀ x, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hc : ConvexOn ℝ univ (fun x => f x - μ / 2 * ‖x‖^2))
    (hL : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hp : 0 < L) (hμ : 0 < μ) (hr : 1 ≤ L/μ)
    (hmin : ∀ x, f u ≤ f x) (o : X) (hD : ‖o-u‖ ≤ D) (hδ : 0 < δ) :
    let q := Real.sqrt (L/μ)
    let K := D*Real.sqrt (L/δ)
    let p := solve G L μ D δ o
    f p.1 - f u ≤ δ ∧ (p.2:ℝ) ≤ 1 + 20*cost q K := by
  let q := Real.sqrt (L/μ)
  let K := D*Real.sqrt (L/δ)
  have he : q^2 = L/μ := Real.sq_sqrt (by positivity)
  have hq : 1 ≤ q := Real.one_le_sqrt.mpr hr
  have hq' : 0 < q := by linarith only [hq]
  have hD' := (norm_nonneg _).trans hD
  have hk : 0 ≤ K := by unfold K; positivity
  change f (solve G L μ D δ o).1 - f u ≤ δ ∧
    ((solve G L μ D δ o).2:ℝ) ≤ 1 + 20*cost q K
  by_cases h : K ≤ q
  · have hs := smooth hf (convex_of_shift hc hμ) hL hp hδ o u hD
    simp only [solve, show D * Real.sqrt (L/δ) ≤ Real.sqrt (L/μ) from h, if_true]
    refine ⟨hs.1, ?_⟩
    change (budget (2*K):ℝ) ≤ 1 + 20*cost q K
    have hc' : 0 ≤ cost q K := le_trans (by positivity) (sandwich hq' hk).1
    have ht : (budget (2*K):ℝ) ≤ 1 + 4*cost q K := hs.2 q hq' h
    linarith only [hc', ht]
  · let m := budget (Real.log (K/q)/Real.log 2)
    obtain ⟨hm,hc'⟩ := block_budget hq (le_of_not_ge h)
    simp only [solve, show ¬ D * Real.sqrt (L/δ) ≤ Real.sqrt (L/μ) from h, if_false]
    constructor
    · have hK : K^2 * δ = L * D^2 := by
        unfold K
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring
      have hh := pow_le_pow_left₀ (div_nonneg hk hq'.le) hm 2
      have he4 : ((2:ℝ)^m)^2 = 4^m := by rw [←pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, he4] at hh
      have hr' : μ * D^2 ≤ 4^m * δ := by
        have h1 := (div_le_iff₀ (by positivity : 0 < q^2)).mp hh
        have h2 := mul_le_mul_of_nonneg_right h1 hδ.le
        rw [hK, he] at h2
        have hid : (4:ℝ)^m * (L/μ) * δ = L * (4^m*δ/μ) := by ring
        rw [hid] at h2
        have hh' := (le_div_iff₀ hμ).mp (le_of_mul_le_mul_left h2 hp)
        linarith only [hh']
      have hb : (4:ℝ)^m * (f (repeatBlocks G L q o m) - f u) ≤ μ/2*D^2 :=
        repeated hf hc hL hp hμ hq he hmin o hD _
      change f (repeatBlocks G L q o m) - f u ≤ δ
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^m)
      linarith only [hb, hr', show 0 ≤ μ*D^2 by positivity]
    · rw [Nat.cast_mul]
      exact hc'.trans (le_add_of_nonneg_left (by norm_num))

end Feasibility.Reductions.Acceleration
