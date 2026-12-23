import Feasibility.ControllerRun
import Feasibility.FreeOracles

/-!
# The comparison-ball cutoff for the edit controller

The iteration counter includes reference corrections and deletions.
The margin uses the norm of the raw row, so that no extra invariant
about the length of each active normal is needed.
-/

noncomputable section
namespace Feasibility.Efficient
open Determinant Endpoint Edits Edits.Controller Matrix Reductions Profile Progress
open Free (V unpack)
open scoped Matrix RealInnerProductSpace

variable {d : Type} [Fintype d] [DecidableEq d] {D r lam : ℝ}

def scale : ℝ := 10/α
theorem scale_ge : 1 ≤ scale := by norm_num [scale,α,w,c]
theorem scale_pos : 0 < scale := lt_of_lt_of_le one_pos scale_ge
theorem gain_scale : α = 10 / scale := by norm_num [scale,α,w,c]

def idealSteps (n v : ℝ) : ℕ := ⌈100*scale/α * (1+cost n v)⌉₊
def idealFactor : ℝ := 100*scale/α + 1

theorem ideal_le {n v : ℝ} (hn : 0 < n) (hv : 0 ≤ v) :
    (idealSteps n v : ℝ) ≤ idealFactor * (1+cost n v) := by
  have hc : 0 ≤ cost n v := (show (0:ℝ) ≤ n*v/(n+v) by positivity).trans (sandwich hn hv).1
  have hp : 0 < α := by norm_num [α,w,c]
  have hs := scale_pos
  have h := Nat.ceil_lt_add_one (show 0 ≤ 100*scale/α * (1+cost n v) by positivity)
  unfold idealSteps idealFactor
  linarith

def margin (r : ℝ) (a : d → ℝ) := r * ‖unpack a‖

theorem ideal_short {k : ℕ} {B : Board (fun _ : d => lam) 0} {z : V d}
    (hlam : 0 < lam) (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r)
    (hl : lam = scale / (D^2/(Fintype.card d:ℝ)+r^2)) (hz : ‖z‖ ≤ D)
    (h : Valid (fun _ => hlam) 1 (le_refl 0) (⇑z) (margin r) (some 1) k B) :
    k < idealSteps (Fintype.card d) (D^2/r^2) := by
  let a := fun i => unpack (B.N i)
  let t := B.S.slackAt B.N (⇑z)
  have hs (i) : r * ‖a i‖ < t i :=
    lt_of_lt_of_le (lt_add_of_pos_left _ (B.S.shift i)) (h.extra.margin i)
  have hs' (i) : 0 < t i := lt_of_le_of_lt (by positivity) (hs i)
  have hb := h.extra.fixed 1 rfl
  have hu := h.run.comparison one_pos (hb.symm ▸ one_pos)
  have he : slackRows B.N t = rows t a := rfl
  rw [hb,show cap 1 0 1 = 0 by norm_num [cap],add_zero,ridge_const,he,volume,det_diagonal,
    Finset.prod_const,Finset.card_univ] at hu
  have htr : ∑ i, ‖a i‖^2 / (t i ^ 2 * lam) ≤ (B.p:ℝ) * (1/(r^2*lam)) := by
    have hi (i) : ‖a i‖^2 / (t i ^ 2 * lam) ≤ 1/(r^2*lam) := by
      rw [div_le_div_iff₀ (by have := hs' i; positivity) (by positivity)]
      have hh := pow_le_pow_left₀ (by positivity) (hs i).le 2
      linarith only [mul_le_mul_of_nonneg_right hh hlam.le]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  have hw : 0 ≤ ∑ i, ‖a i‖^2 / (t i ^ 2 * lam) := Finset.sum_nonneg fun i _ => by positivity
  have hlog := (separation_bound t a hn hlam).trans
    (log_cost hn hr scale_pos hl (Nat.cast_nonneg B.p) (Nat.cast_le.mpr h.count) hw htr)
  have hrad := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hlam.le).trans
    (ridge_cost hn hr scale_pos.le hl)
  have herr : 4*ξ^2/c ≤ 1 := by norm_num [ξ,c]
  apply Nat.cast_lt (α := ℝ) |>.mp
  exact lt_of_lt_of_le (cutoff hn hr scale_ge gain_scale (T := (k:ℝ))
    (by linarith only [hu,hlog,hrad,herr])) (Nat.le_ceil _)

end Feasibility.Efficient
