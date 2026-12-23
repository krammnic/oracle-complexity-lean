import Feasibility.EfficientSmoothLoop
import Feasibility.EfficientLipschitzBudget

/-!
# From a first-order oracle to a scheduled smooth execution

The lifted branch keeps the online tape in its return state. A query
is made on every iteration, including a correction or deletion, and
there is one initial value call. The strongly convex branch uses the
existing restarted accelerated iteration when it is cheaper.
-/
noncomputable section
namespace Feasibility.Efficient.Lift
open Determinant Endpoint Edits Matrix Reductions Profile Edits.Controller
open Free (V Access cost_nonneg)
open Free.Lift (oracle Can run_access blocks_access)
open scoped Matrix RealInnerProductSpace
variable {d : Type} [Fintype d] [DecidableEq d]
variable {U A L δ D K n μ : ℝ} {x : V d} {f : V d → ℝ} {G : V d → V d}

def basic (O : V d → ℝ × V d) (o : V d) (n D L δ K : ℝ) : V d × ℕ :=
  let U := L*D^2
  let A := n*K/(n+K)*δ
  let l := scale / (D^2/n + A/L)
  if hp : 0 < l ∧ 0 < U ∧ 0 ≤ A ∧ 1 ≤ K then
    let P : Params d := ⟨o,l,U,A,(O o).1+A,L,hp.1,hp.2.1,hp.2.2.1⟩
    ((loop O (cutoffSteps n K) (beginRun P)).y,cutoffSteps n K + 1)
  else (o,0)

theorem basic_bound (O : V d → ℝ × V d) (o : V d)
    (hn : 1 ≤ n) (hK : 0 ≤ K) :
    ((basic O o n D L δ K).2:ℝ) ≤ (factor+1)*(1+cost n K) := by
  have hc := cost_nonneg (by linarith : 0 < n) hK
  have hf := factor_pos
  dsimp only [basic]
  split
  · rw [Nat.cast_add,Nat.cast_one]
    have hb : (cutoffSteps n K:ℝ) ≤ factor*(1+cost n K) := cutoff_le hn hK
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
  let l := scale / (D^2/n + A/L)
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
    have hl : 0 < l := by have := scale_pos; unfold l; positivity
    have ht : 0 < l ∧ 0 < U ∧ 0 ≤ A ∧ 1 ≤ K := ⟨hl,hU,hA.le,hu⟩
    rw [basic,dif_pos ht]
    have hq := lifted_quadratic hn hl hp hδ hu hK2 rfl rfl (show A = _ from rfl)
      (norm_nonneg _) hD (hmin o) hinit
    let P : Params d := ⟨o,l,U,A,f o+A,L,hl,hU,hA.le⟩
    exact accurate P hd hn1 hδ hp hk rfl hK2 rfl rfl rfl hq hc hsup hupper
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
    norm_num [factor,scale,Progress.α,Progress.w,Progress.c]
    linarith
  · rename_i h
    rw [min_eq_left (le_of_not_ge h)]
    exact smooth hf (Acceleration.convex_of_shift hc hμ) hg hn hL.le hδ hmin o hD


theorem plain_access (o : V d) (D L δ : ℝ) :
    Can d (fun O => plain O o D L δ) := by
  dsimp only [plain,basic]
  split
  · rename_i h
    let n := (Fintype.card d : ℝ)
    let K := D*Real.sqrt (L/δ)
    let A := n*K/(n+K)*δ
    let p := fun r : ℝ × V d => (⟨o,_,_,A,r.1+A,L,h.1,h.2.1,h.2.2.1⟩ : Params d)
    exact Access.ask (allowed:=fun _ => True) (A:=ℝ × V d) o trivial
      (fun r O => ((loop O (cutoffSteps n K) (beginRun (p r))).y,cutoffSteps n K))
      (fun _ => loop_access _ _)
  · exact Access.done _

theorem strong_access (o : V d) (D L μ δ : ℝ) :
    Can d (fun O => strong O o D L μ δ) := by
  dsimp only [strong,Acceleration.solve]
  split
  · split
    · exact (run_access _ _ _).map Prod.fst
    · exact blocks_access _ _ _ _
  · exact plain_access _ _ _ _


/-- The cost certificate is indexed by the same initial reply and
the same sequence of queries as the actual return value. -/
def Work (O : V d → ℝ × V d) (o : V d) (D L δ a : ℝ) : Prop :=
  let n := (Fintype.card d : ℝ)
  let K := D * Real.sqrt (L/δ)
  let U := L*D^2
  let A := n*K/(n+K)*δ
  let l := scale / (D^2/n + A/L)
  if hp : 0 < l ∧ 0 < U ∧ 0 ≤ A ∧ 1 ≤ K then
    let P : Params d := ⟨o,l,U,A,(O o).1+A,L,hp.1,hp.2.1,hp.2.2.1⟩
    let R := loop O (cutoffSteps n K) (beginRun P)
    plain O o D L δ = (R.y, R.t+1) ∧
      Budget P.U (initial P.hu P.A P.lam) R.mem.tape (dim_pos d) a R.t R.B
  else plain O o D L δ = (o,0)

theorem paid (O : V d → ℝ × V d) (o : V d) (D L δ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Work O o D L δ a := by
  dsimp only [Work,plain,basic]
  split
  · rename_i hp
    refine ⟨congrArg (fun j => (_,j+1)) (loop_time O _ _ |>.trans (Nat.zero_add _)).symm,
      Memory.budget _ _ (ridge_pos hp.1 hp.2.1) hp.2.2.1 ha⟩
  · rfl

theorem scheduled_smooth (hf : ∀ z, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ z y, ‖G z - G y‖ ≤ L*‖z-y‖)
    (hn : 1 ≤ (Fintype.card d:ℝ)) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hmin : ∀ z, f x ≤ f z) (o : V d) (hD : ‖o-x‖ ≤ D) {a : ℝ} (ha : 0 ≤ a) :
    let p := plain (oracle f G) o D L δ
    Can d (fun O => plain O o D L δ) ∧ Work (oracle f G) o D L δ a ∧
    f p.1 - f x ≤ δ ∧ (p.2:ℝ) ≤ (factor+1)*(1+cost (Fintype.card d) (D*Real.sqrt (L/δ))) :=
  ⟨plain_access _ _ _ _,paid _ _ _ _ _ ha,smooth hf hc hg hn hL hδ hmin o hD⟩

end Feasibility.Efficient.Lift
