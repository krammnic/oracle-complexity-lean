import Feasibility.FreeValuesBlocks

/-!
# Exact function values for the strongly convex smooth class

Halve the radius in each restarted block. When the dimension is small
or the target is coarse, run the plain method once.
-/
noncomputable section
namespace Feasibility.Free.Values
open Reductions Profile
open scoped RealInnerProductSpace
variable {d : Type} [Fintype d] [DecidableEq d]
variable {L δ D K n μ q : ℝ} {x : V d} {f : V d → ℝ} {G : V d → V d}

def rounds (K q : ℝ) := Iteration.budget (Real.log (K/q)/Real.log 2)

def strong (f : V d → ℝ) (o : V d) (D L μ δ : ℝ) : V d × ℕ :=
  let q := Real.sqrt (L/μ)
  let K := D*Real.sqrt (L/δ)
  if q ≤ (Fintype.card d:ℝ) ∧ q < K then blocks f o D L μ (rounds K q)
  else plain f o D L δ

theorem strong_access (o : V d) (D L μ δ : ℝ) :
    Can d (fun f => strong f o D L μ δ) := by
  dsimp only [strong]
  split
  · exact blocks_access _ _ _ _ _
  · exact plain_access _ _ _ _

theorem finished (hL : 0 < L) (hμ : 0 < μ) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hK2 : K^2*δ = L*D^2) (hq : 1 ≤ q) (he : q^2 = L/μ)
    (h : q ≤ K) :
    μ * D^2 ≤ 4^(rounds K q) * δ := by
  let m := rounds K q
  have hp : 0 < q := by linarith
  have hm : K/q ≤ (2:ℝ)^m := (Acceleration.block_budget hq h).1
  have hh := pow_le_pow_left₀ (div_nonneg hK hp.le) hm 2
  have he4 : ((2:ℝ)^m)^2 = 4^m := by rw [←pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_pow, he4] at hh
  have h1 := (div_le_iff₀ (by positivity : 0 < q^2)).mp hh
  have h2 := mul_le_mul_of_nonneg_right h1 hδ.le
  rw [hK2, he] at h2
  have hid : (4:ℝ)^m * (L/μ) * δ = L * (4^m*δ/μ) := by ring
  rw [hid] at h2
  have hh' := (le_div_iff₀ hμ).mp (le_of_mul_le_mul_left h2 hL)
  linarith only [hh']

theorem plain_enough (hn : 0 < n) (hq : 0 < q) (hk : 0 ≤ K)
    (h : ¬ (q ≤ n ∧ q < K)) :
    scale n * (1+cost n K) ≤ 20 * scale n * (1+cost (min n q) K) := by
  rw [mul_comm 20, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (scale_pos hn).le
  rcases le_total n q with hnq|hqn
  · rw [min_eq_left hnq]
    linarith only [cost_nonneg hn hk]
  · have h' : K ≤ q := le_of_not_gt fun hh => h ⟨hqn,hh⟩
    rw [min_eq_right hqn]
    linarith only [hk,(sandwich hn hk).2,(small hq hk h').1]

theorem strong_smooth (hf : ∀ z, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hc : ConvexOn ℝ Set.univ (fun z => f z - μ/2 * ‖z‖^2))
    (hg : ∀ z y, ‖G z - G y‖ ≤ L*‖z-y‖)
    (hn : 1 ≤ (Fintype.card d:ℝ)) (hL : 0 < L) (hμ : 0 < μ)
    (hr : 1 ≤ L/μ) (hδ : 0 < δ)
    (hmin : ∀ z, f x ≤ f z) (o : V d) (hD : ‖o-x‖ ≤ D) :
    let p := strong f o D L μ δ
    let b := min (Fintype.card d:ℝ) (Real.sqrt (L/μ))
    f p.1 - f x ≤ δ ∧ (p.2:ℝ) ≤ 20*scale (Fintype.card d)*
      (1+cost b (D*Real.sqrt (L/δ))) := by
  let q := Real.sqrt (L/μ)
  let K := D*Real.sqrt (L/δ)
  have he : q^2 = L/μ := Real.sq_sqrt (by positivity)
  have hq : 1 ≤ q := Real.one_le_sqrt.mpr hr
  have hp : 0 < q := by linarith
  have hd := (norm_nonneg _).trans hD
  have hk : 0 ≤ K := by unfold K; positivity
  have hn' : 0 < (Fintype.card d:ℝ) := by linarith
  dsimp only [strong]
  split
  · rename_i h
    let m := rounds K q
    have hkp : q < K := h.2
    have hK : K^2 * δ = L * D^2 := by
      unfold K
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    have hd' : 0 < D := lt_of_le_of_ne hd (by
      intro hzero
      unfold K at hkp
      rw [← hzero,zero_mul] at hkp
      linarith)
    obtain ⟨_,hb,hval⟩ := blocks_bound hf hc hg hn hL hμ hq he hmin o hd' hD m
    rw [min_eq_right h.1]
    constructor
    · have hfin := finished hL hμ hδ hk hK hq he hkp.le
      have hh := hval (show 0 < m by unfold m rounds Iteration.budget; omega)
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^m)
      linarith only [hh,hfin,show 0 ≤ μ*D^2 by positivity]
    · refine hb.trans ?_
      rw [mul_comm 20,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (scale_pos hn').le
      have hh : (m:ℝ) * Iteration.budget (4*q) ≤ 20 * cost q K :=
        (Acceleration.block_budget hq hkp.le).2
      linarith only [hh]
  · rename_i h
    have hh := smooth hf (Acceleration.convex_of_shift hc hμ) hg hn hL.le hδ hmin o hD
    exact ⟨hh.1,hh.2.trans (plain_enough hn' hp hk h)⟩

theorem scale_linear (hn : 1 ≤ n) : scale n ≤ (3*(2*factor+1))*n := by
  have hf := factor_pos
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*factor+1)]

end Feasibility.Free.Values
