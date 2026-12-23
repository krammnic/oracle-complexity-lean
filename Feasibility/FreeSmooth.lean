import Feasibility.FreeLoop
import Feasibility.FreeOraclesFinal
import Feasibility.ReductionsNear
import Feasibility.ReductionsAccelerationRestart

/-! # Query upper bounds for both smooth classes at every scale -/
noncomputable section
namespace Feasibility.Free.Lift
open Determinant Endpoint Edits Matrix Reductions Profile
open scoped Matrix RealInnerProductSpace
variable {d : Type} [Fintype d] [DecidableEq d]
variable {U A L δ D K n μ : ℝ} {x : V d} {f : V d → ℝ} {G : V d → V d}

def basic (O : V d → ℝ × V d) (o : V d) (n D L δ K : ℝ) : V d × ℕ :=
  let U := L*D^2
  let A := n*K/(n+K)*δ
  let l := C / (D^2/n + A/L)
  if hp : 0 < l ∧ 0 < U ∧ 0 ≤ A ∧ 1 ≤ K then
    let r := loop O o L (budget n K) (start hp.1 hp.2.1 hp.2.2.1) o (O o).1
    (r.1,r.2.length+1)
  else (o,0)

theorem basic_bound (O : V d → ℝ × V d) (o : V d)
    (hn : 0 < n) (hK : 0 ≤ K) :
    ((basic O o n D L δ K).2:ℝ) ≤ (factor+1)*(1+cost n K) := by
  have hc := cost_nonneg hn hK
  have hf := factor_pos
  dsimp only [basic]
  split
  · rw [count,Nat.cast_add,Nat.cast_one]
    have hb : (budget n K:ℝ) ≤ factor*(1+cost n K) := budget_le hn hK
    linarith
  · simp only [Nat.cast_zero]; positivity

theorem basic_spec (o : V d) (hd : n = Fintype.card d)
    (hn1 : 1 ≤ n) (hL : 0 ≤ L) (hδ : 0 < δ) (hD : ‖o-x‖ ≤ D)
    (hK : 0 ≤ K) (hK2 : K^2 = L*D^2/δ)
    (hc : ConvexOn ℝ Set.univ f) (hmin : ∀ z, f x ≤ f z)
    (hsup : ∀ q b, f q + ⟪G q,b-q⟫ ≤ f b)
    (hupper : ∀ q a, f (q+a) ≤ f q + ⟪G q,a⟫ + L / 2 * ‖a‖^2)
    (hinit : f o ≤ f x + L/2*‖o-x‖^2) :
    f (basic (oracle f G) o n D L δ K).1 - f x ≤ δ := by
  let U := L*D^2
  let A := n*K/(n+K)*δ
  let l := C / (D^2/n + A/L)
  have hn : 0 < n := by linarith
  by_cases hu : 1 ≤ K
  · have hk : 0 < K := by linarith
    have hU : 0 < U := by
      unfold U
      rw [← (eq_div_iff hδ.ne').mp hK2]
      positivity
    have hp : 0 < L := lt_of_le_of_ne hL (by
      intro he
      simp [U,← he] at hU)
    have hA : 0 < A := by unfold A; positivity
    have hl : 0 < l := by unfold l C; positivity
    have ht : 0 < l ∧ 0 < U ∧ 0 ≤ A ∧ 1 ≤ K := ⟨hl,hU,hA.le,hu⟩
    rw [basic,dif_pos ht]
    have hq := lifted_quadratic hn hl hp hδ hu hK2 rfl rfl (show A = _ from rfl)
      (norm_nonneg _) hD (hmin o) hinit
    refine accurate o x hd hδ hp hn1 hk rfl hK2 (show A = _ from rfl)
      (show l = _ from rfl) hq hc hsup hupper (budget n K) 0 (start hl hU hA.le)
      o (f o) (by omega) (by simp) ?_ ?_ le_rfl
    · simpa only [Nat.cast_zero,mul_zero] using start_live (d:=d) hl hU hA.le
    · exact ⟨rfl,rfl,rfl,fun p => by rw [start_h]; ring,fun i => i.elim⟩
  · rw [basic,dif_neg (fun h => hu h.2.2.2)]
    change f o - f x ≤ δ
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2) hL
    have hb : L*D^2/δ ≤ 1 := by rw [← hK2]; nlinarith
    linarith only [hδ,ha,hinit,(div_le_iff₀ hδ).mp hb]

def plain (O : V d → ℝ × V d) (o : V d) (D L δ : ℝ) :=
  basic O o (Fintype.card d) D L δ (D*Real.sqrt (L/δ))

theorem smooth (hf : ∀ z, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ z y, ‖G z - G y‖ ≤ L*‖z-y‖)
    (hn : 1 ≤ (Fintype.card d:ℝ)) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hmin : ∀ z, f x ≤ f z) (o : V d) (hD : ‖o-x‖ ≤ D) :
    let p := plain (oracle f G) o D L δ
    f p.1 - f x ≤ δ ∧ (p.2:ℝ) ≤ (factor+1)*(1+cost (Fintype.card d) (D*Real.sqrt (L/δ))) := by
  have hd := (norm_nonneg _).trans hD
  have hk : 0 ≤ D*Real.sqrt (L/δ) := by positivity
  have he : (D*Real.sqrt (L/δ))^2 = L*D^2/δ := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hz : G x = 0 := by
    rcases hL.eq_or_lt with h|h
    · have h1 := (hmin _).trans (Acceleration.upper hf hg x (-G x))
      rw [inner_neg_right,real_inner_self_eq_norm_sq,← h] at h1
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (G x)])
    · exact Near.stationary hf hg h hmin
  refine ⟨basic_spec o rfl hn hL hδ hD hk he hc hmin (Acceleration.support hf hc)
    (Acceleration.upper hf hg) ?_,basic_bound _ _ (by linarith) hk⟩
  simpa only [hz,inner_zero_left,add_zero,add_sub_cancel] using Acceleration.upper hf hg x (o-x)

def strong (O : V d → ℝ × V d) (o : V d) (D L μ δ : ℝ) :=
  if Real.sqrt (L/μ) ≤ Fintype.card d then Acceleration.solve (fun z => (O z).2) L μ D δ o
  else plain O o D L δ

theorem strong_smooth (hf : ∀ z, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hc : ConvexOn ℝ Set.univ (fun z => f z - μ / 2 * ‖z‖^2))
    (hg : ∀ z y, ‖G z - G y‖ ≤ L*‖z-y‖)
    (hn : 1 ≤ (Fintype.card d:ℝ)) (hL : 0 < L) (hμ : 0 < μ)
    (hr : 1 ≤ L/μ) (hδ : 0 < δ)
    (hmin : ∀ z, f x ≤ f z) (o : V d) (hD : ‖o-x‖ ≤ D) :
    let p := strong (oracle f G) o D L μ δ
    let b := min (Fintype.card d:ℝ) (Real.sqrt (L/μ))
    f p.1 - f x ≤ δ ∧ (p.2:ℝ) ≤ (factor+1)*(1+cost b (D*Real.sqrt (L/δ))) := by
  dsimp only [strong]
  split
  · rename_i h
    rw [min_eq_right h]
    have hh := Acceleration.strong hf hc hg hL hμ hr hmin o hD hδ
    have hd := (norm_nonneg _).trans hD
    have hp := cost_nonneg (show 0 < Real.sqrt (L/μ) by positivity)
      (show 0 ≤ D*Real.sqrt (L/δ) by positivity)
    refine ⟨hh.1,hh.2.trans ?_⟩
    dsimp only
    norm_num [factor,C,gain]
    linarith
  · rename_i h
    rw [min_eq_left (le_of_not_ge h)]
    exact smooth hf (Acceleration.convex_of_shift hc hμ) hg hn hL.le hδ hmin o hD

end Feasibility.Free.Lift
