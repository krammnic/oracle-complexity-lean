import Feasibility.FreeOraclesLipschitz
import Feasibility.FreeLipschitz

/-! # Complete Lipschitz query bounds at every scale

The first solver uses the global radius. A second version accepts an
arbitrary new origin and an upper bound on its distance to a minimizer.
It keeps the original domain guard throughout the restarts.
-/
noncomputable section
namespace Feasibility.Free
open Reductions Profile
variable {d : Type} [Fintype d] [DecidableEq d] {D G δ τ η μ : ℝ}
    {y : V d} {f : V d → ℝ} {F : V d → ℝ × V d}

def factor : ℝ := 100*C/gain+1
theorem factor_pos : 0 < factor := by norm_num [factor,C,gain]

theorem cost_nonneg {n v : ℝ} (hn : 0 < n) (hv : 0 ≤ v) : 0 ≤ cost n v :=
  (show 0 ≤ n*v/(n+v) by positivity).trans (sandwich hn hv).1

def ordinary (F : V d → ℝ × V d) (D G δ : ℝ) : V d × ℕ :=
  if G*D ≤ δ then (0,0) else minimize F D 0 D (δ/(2*G))

/-- The selected point is the best of the saved approximate values.
The output count excludes all the domain-only cuts. -/
theorem inexact (hF : approximate f D τ η F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 ≤ G) (hδ : 0 < δ) :
    let p := ordinary F D G δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ+τ+2*η ∧
      (p.2 : ℝ) ≤ 4*factor*(1+cost (Fintype.card d) ((G*D/δ)^2)) := by
  have hD := (norm_nonneg _).trans hy
  have hp := factor_pos
  by_cases ht : G*D ≤ δ
  · have hτ : 0 ≤ τ := by
      have hh := (hF y hy).2 y hy
      rw [sub_self,inner_zero_right] at hh
      linarith only [hh]
    have hη := (abs_nonneg _).trans (hF y hy).1
    have hc := cost_nonneg hn (sq_nonneg (G*D/δ))
    rw [ordinary,if_pos ht]
    simp only [norm_zero,Nat.cast_zero]
    exact ⟨hD,by linarith only [zero_accurate hy hG hf ht,hτ,hη],by positivity⟩
  have ht' := lt_of_not_ge ht
  have hg := pos_of_mul_pos_left (hδ.trans ht') hD
  have hr : 0 < δ/(2*G) := by positivity
  obtain ⟨hz,hball⟩ := near_optimal_ball hy hg hδ ht' hf
  obtain ⟨hb,hv,hq⟩ := minimize_ball (o:=0) (B:=D) hF hn hr hball (by rwa [sub_zero])
  rw [ordinary,if_neg ht]
  refine ⟨hb,hv,hq.trans ?_⟩
  rw [mul_comm 4, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith only [profile_four hn G hδ D]

theorem lipschitz (hF : exactOracle f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 ≤ G) (hδ : 0 < δ) :
    let p := ordinary F D G δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧
      (p.2 : ℝ) ≤ 4*factor*(1+cost (Fintype.card d) ((G*D/δ)^2)) := by
  simpa only [add_zero,mul_zero] using inexact hF.approx hf hy hn hG hδ

def solve (F : V d → ℝ × V d) (D G : ℝ) (o : V d) (B e : ℝ) : V d × ℕ :=
  if G*D ≤ e then (0,0)
  else minimize F D o (B+e/(2*G)) (e/(2*G))

/-- Moving a boundary minimizer inward by at most r increases the
radius bound about the new origin from B to at most B+r. -/
theorem solve_spec (hF : exactOracle f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 < G)
    (o : V d) (B e : ℝ) (ho : ‖y-o‖ ≤ B) (he : 0 < e) :
    let p := solve F D G o B e
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ e ∧
      (p.2 : ℝ) ≤ factor*(1+cost (Fintype.card d) (((B+e/(2*G))/(e/(2*G)))^2)) := by
  have hD := (norm_nonneg _).trans hy
  by_cases ht : G*D ≤ e
  · have hp := factor_pos
    have hc := cost_nonneg hn (sq_nonneg ((B+e/(2*G))/(e/(2*G))))
    rw [solve,if_pos ht]
    simp only [norm_zero,Nat.cast_zero]
    exact ⟨hD,zero_accurate hy hG.le hf ht,by positivity⟩
  have ht' := lt_of_not_ge ht
  have hDp := pos_of_mul_pos_right (he.trans ht') hG.le
  let r := e/(2*G)
  let z := (1-r/D) • y
  have hr : 0 < r := by unfold r; positivity
  have hrd : r ≤ D := by
    exact (div_le_iff₀ (by positivity : 0 < 2*G)).mpr (by linarith only [ht',he])
  have hz : ‖z-o‖ ≤ B+r := by
    have hh := norm_sub_le (y-o) (y-z)
    rw [sub_sub_sub_cancel_left] at hh
    exact hh.trans (add_le_add ho (inset_ball hy hDp hr.le hrd).2.1)
  have hh := minimize_ball hF.approx hn hr (near_optimal_ball hy hG he ht' hf).2 hz
  rw [solve,if_neg ht,div_pow]
  simpa only [add_zero,mul_zero] using hh

/-- The actual number of domain-valid oracle calls across all restarts. -/
theorem strong_lipschitz (hF : exactOracle f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u)
    (hμ : 0 < μ) (hG : 0 < G) (hcond : μ*D ≤ G/2) (hδ : 0 < δ)
    (hn : 0 < Fintype.card d) :
    let n := (Fintype.card d : ℝ)
    let p := FreeLipschitz.runCount (solve F D G) n D G μ δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧
      (p.2 : ℝ) ≤ 200*factor*(1+cost n (min ((G*D/δ)^2) (G^2/(μ*δ)))) := by
  have hp : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast hn
  exact FreeLipschitz.strongCount (solve_spec hF hf hy (lt_of_lt_of_le one_pos hp) hG)
    hy hc hmin hμ hG hcond hδ hp factor_pos.le

end Feasibility.Free
