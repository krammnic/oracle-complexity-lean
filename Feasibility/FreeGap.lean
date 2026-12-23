import Feasibility.EditRank
import Feasibility.DeterminantSeparation

/-! # A comparison argument without computational restrictions
Use the determinant at current slacks and retain all cuts. Query an
approximate global minimizer. An asymmetric Jensen gap forces progress
for every possible new constraint. This section counts only oracle calls. -/
noncomputable section
namespace Feasibility.Free
open Determinant Endpoint Edits Matrix
open scoped Matrix RealInnerProductSpace
variable {s t z p D : ℝ}

def penalty : ℝ := 1/1000000
def tol : ℝ := 1/1000000000000
def gain : ℝ := 1/10000000000

theorem scalar_gap (hp : 0 < p) (hp' : p ≤ 1/2) (hs : 0 < s) (ht : 0 < t)
    (hz : z = (1-p)*s+p*t) (hb : z ≤ 2*s) :
    p^2/64 * (rel s t)^2 ≤ Real.log z - ((1-p)*Real.log s+p*Real.log t) := by
  have hl : s/2 ≤ z := by nlinarith
  have hz' : 0 < z := by linarith
  have ha := rel_remainder hz' hs (by norm_num : (0:ℝ) ≤ 1)
    (by rw [rel,sub_le_iff_le_add,div_le_iff₀ hz']; linarith)
  have hc := rel_log hz' ht
  have hzero : (1-p)*rel z s+p*rel z t = 0 := by
    unfold rel
    field_simp
    linarith only [hz]
  have hw : (rel z s)^2 / 8 ≤ rel z s - (Real.log s-Real.log z) := by
    norm_num at ha
    exact ha
  have he : z * rel z s = -p * rel s t * s := by
    unfold rel
    field_simp
    rw [hz]; ring
  have ha' : p^2 * (rel s t)^2 ≤ 4 * (rel z s)^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
    have hsq := pow_le_pow_left₀ hz'.le hb 2
    have hh := congrArg (fun x : ℝ => x^2) he
    dsimp only at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hsq (sq_nonneg (rel z s))]
  linarith only [ha',hzero,mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ 1-p),
    mul_le_mul_of_nonneg_left hc hp.le,
    mul_le_mul_of_nonneg_right hp' (sq_nonneg (rel z s))]

variable {ι d : Type*} [Fintype d] [DecidableEq d] [Fintype ι] {l : d → ℝ}

def barrier (l : d → ℝ) (M : Matrix ι d ℝ) (ρ s : ι → ℝ) :=
  volume l (slackRows M s) + penalty * ∑ i, (Real.log (ρ i)-Real.log (s i))

theorem barrier_gap (hl : ∀ j, 0 < l j) (M : Matrix ι d ℝ) (ρ s t z : ι → ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hz : ∀ i, z i = (1-p)*s i+p*t i) (hb : ∀ i, z i ≤ 2*s i) :
    barrier l M ρ z + (penalty*p^2/64)*(∑ i, (rel (s i) (t i))^2) ≤
      (1-p)*barrier l M ρ s + p*barrier l M ρ t := by
  have h0 : 0 ≤ 1-p := by linarith
  have hpos (i) : 0 < z i := by
    rw [hz i]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h0 (hs i).le) (mul_pos hp (ht i))
  have hσ := fun i => (projection_row hl (slackRows M z) i).2.1
  let σ := score l (slackRows M z)
  have ha := reference_support hl M z s hpos hs
  have hb' := reference_support hl M z t hpos ht
  have h (i) : penalty*(Real.log (ρ i) - Real.log (z i)) +
      penalty*p^2/64 * (rel (s i) (t i))^2 ≤
      (1-p)*(σ i * (-Real.log (s i) - -Real.log (z i)) + penalty*(Real.log (ρ i)-Real.log (s i))) +
      p*(σ i * (-Real.log (t i) - -Real.log (z i)) + penalty*(Real.log (ρ i)-Real.log (t i))) := by
    have hg := scalar_gap hp hp' (hs i) (ht i) (hz i) (hb i)
    have hσ' : 0 ≤ σ i := hσ i
    have hh := mul_le_mul_of_nonneg_left (le_trans (by positivity) hg) hσ'
    linarith only [hh,mul_le_mul_of_nonneg_left hg (by norm_num [penalty] : 0 ≤ penalty)]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hu
  unfold σ at hu
  unfold barrier
  linarith only [hu,mul_le_mul_of_nonneg_left ha h0,mul_le_mul_of_nonneg_left hb' hp.le]

end Feasibility.Free
