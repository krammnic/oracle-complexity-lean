import Feasibility.ReductionsErrorValues
import Feasibility.DeterminantSmooth

/-! # The general-margin cutoff of Appendix G -/
noncomputable section
namespace Feasibility.Reductions.Error

open Determinant Profile
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {lam U L D K C α δ A n T p : ℝ}

theorem scalar_cost (hp : 0 ≤ p) (hC : 0 < C) (hK : 1 ≤ K) :
    Real.log (1 + 16*p*K^4) ≤ 16*C + 4*Real.log K + p/C := by
  have hk := one_le_pow₀ hK (n := 4)
  have hk' : 0 < K := by linarith
  have hv : 1 ≤ (1+16*C)*K^4 := one_le_mul_of_one_le_of_one_le (by linarith) hk
  have hi : 16*C*K^4*(p/C) = 16*p*K^4 := by field_simp; ring
  have hc := Smooth.charge (u := p/C) (by positivity) hv
    (by positivity : 0 < 1+16*p*K^4) (by
      linarith only [hk,hi,show 0 ≤ 16*C*K^4 by positivity,show 0 ≤ K^4*(p/C) by positivity])
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hc
  norm_num at hc
  linarith only [hc,Real.log_le_sub_one_of_pos (by positivity : 0 < 1+16*C)]

/-- The progress and endpoint comparison are hypotheses. The actual
lifted matrix is used. The slack margin may come from forward_cut or
margin with any nonnegative insertion shift. -/
theorem general_cutoff (s : ι → ℝ) (G : ι → EuclideanSpace ℝ d)
    (hn : 0 < n) (hd : (Fintype.card d : ℝ) = n) (hp : (Fintype.card ι : ℝ) ≤ T)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hδ : 0 < δ) (hL : 0 < L) (hA : 0 < A)
    (hα : α = 10/C) (hU : U = K^2*δ) (hD : U = L*D^2)
    (hl : lam = C/(D^2/n + A/L))
    (hs : ∀ i, δ/4 + ‖G i‖ * Real.sqrt (A/(2*L)) ≤ s i)
    (hb : α*T ≤ lam*D^2/2 + 2 + Real.log (2*K^2) + 2*A/δ +
      liftedLog lam U s G / 2 + 1) :
    T < 100*C/α * (1 + cost n (U/A) + A/δ + Real.log K) := by
  have hc : 0 < C := by linarith
  have hk : 0 < K := by linarith
  have hu : 0 < U := by rw [hU]; positivity
  have ha : 0 < α := by rw [hα]; positivity
  have hlam : 0 < lam := by rw [hl]; positivity
  have h2 : U = (Real.sqrt 2 * K)^2 * (δ/2) := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),hU]; ring
  obtain ⟨htr,hlev⟩ := Smooth.trace_bounds s G (by positivity : 0 < δ/2)
    (by positivity : 0 < 2*L) hA hlam h2
    (by intro i; rw [show δ/2/2 = δ/4 by ring]; exact hs i)
  let r := Real.sqrt (A/L)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = A/L := Real.sq_sqrt (by positivity)
  have hlr : lam = C/(D^2/n + r^2) := by rw [hr2]; exact hl
  have hre : D^2/r^2 = U/A := by rw [hr2,hD]; field_simp; ring
  have hrad := ridge_cost hn hr hc.le hlr
  rw [hre] at hrad
  let p := (Fintype.card ι : ℝ)
  have htr' : (∑ i, ‖G i‖^2 / (s i ^ 2 * lam)) ≤ (2*p)*(1/(r^2*lam)) := by
    refine htr.trans_eq ?_
    rw [hr2]
    unfold p
    field_simp
    ring
  have hsp := log_cost hn hr hc hlr (by unfold p; positivity : 0 ≤ 2*p)
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    (Finset.sum_nonneg fun i _ => by positivity) htr'
  rw [hre] at hsp
  have hlev' : (∑ i, U^2 / s i ^ 2) ≤ 16*p*K^4 := by
    refine hlev.trans_eq ?_
    rw [mul_pow,show Real.sqrt 2 ^ 4 = 4 by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]; norm_num]
    unfold p
    ring
  have ht := (Real.log_le_log (by positivity)
    (add_le_add_left hlev' 1)).trans (scalar_cost (p := p) (by unfold p; positivity) hc hK)
  have hdet := lifted_bound s G (by rwa [hd]) hlam hu
  rw [hd] at hdet
  have hf : 0 ≤ cost n (U/A) := le_trans (by positivity) (sandwich hn (by positivity)).1
  have hg := Real.log_nonneg hK
  have he : α*T = 10*(T/C) := by rw [hα]; ring
  have hcount : α*(100*C/α*(1+cost n (U/A)+A/δ+Real.log K)) =
      100*C*(1+cost n (U/A)+A/δ+Real.log K) := by field_simp; ring
  have ht' := div_le_div_of_nonneg_right hp hc.le
  change p/C ≤ T/C at ht'
  have hcap : Real.log (2*K^2) ≤ 1 + 2*Real.log K := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply lt_of_mul_lt_mul_left _ ha.le
  rw [hcount]
  have had : 0 ≤ A/δ := by positivity
  rw [mul_div_assoc 2 T C] at hsp
  rw [mul_div_assoc 2 A δ] at hb
  linarith only [hb,he,hC,hcap,hsp,ht,hdet,hrad,ht',hg,hf,had,
    le_mul_of_one_le_left hf hC,le_mul_of_one_le_left hg hC,le_mul_of_one_le_left had hC]

end Feasibility.Reductions.Error
