import Feasibility.FreeValuesAccess

/-! # Exact value queries for unconstrained smooth convex minimization -/

noncomputable section
namespace Feasibility.Free.Values
open Determinant Endpoint Matrix Reductions Profile Lift
open scoped Matrix RealInnerProductSpace
variable {d : Type} [Fintype d] [DecidableEq d]
variable {U A L δ D K n μ l : ℝ} {x : V d} {f : V d → ℝ} {G : V d → V d}

def basic (f : V d → ℝ) (o : V d) (n D L δ K : ℝ) : V d × ℕ :=
  let U := (2*L)*D^2
  let A := n*K/(n+K)*(δ/2)
  let l := C / (D^2/n + A/(2*L))
  if hp : 0 < l ∧ 0 < U ∧ 0 ≤ A ∧ 1 ≤ K then
    (run f o D L δ (budget n K) (start hp.1 hp.2.1 hp.2.2.1) o (f o),
      budget n K * (Fintype.card d+2) + 1)
  else (o,0)

def plain (f : V d → ℝ) (o : V d) (D L δ : ℝ) :=
  basic f o (Fintype.card d) D L δ (2*(D*Real.sqrt (L/δ)))

theorem plain_access (o : V d) (D L δ : ℝ) :
    Can d (fun f => plain f o D L δ) := by
  dsimp only [plain,basic]
  split
  · rename_i h
    exact Access.ask (allowed:=fun _ => True) (A:=ℝ) o trivial
      (fun r f => (run f o D L δ (budget (Fintype.card d) (2*(D*Real.sqrt (L/δ))))
        (start h.1 h.2.1 h.2.2.1) o r,
        budget (Fintype.card d) (2*(D*Real.sqrt (L/δ))) * (Fintype.card d+2)))
      (fun r => run_access _ _ _ _ _ _ _ _)
  · exact Access.done _

theorem vertical_bound {r E b : ℝ} (hn : 0 < n) (hl : 0 < l) (hL : 0 < L)
    (hδ : 0 < δ) (hk : 1 ≤ K) (hk' : K^2 = U/(δ/2)) (hU : U = (2*L)*D^2)
    (hA : A = n*K/(n+K)*(δ/2)) (hr : 0 ≤ r) (hrD : r ≤ D)
    (hmin : b ≤ E) (hinit : E ≤ b+L/2*r^2) :
    (l*r^2 + (b+δ/2-(E+A))^2/U^2)/2 ≤ l*D^2/2 + 2 := by
  have hp : 0 < K := by linarith
  have he : K^2*(δ/2) = U := (eq_div_iff (by positivity)).mp hk'
  have hu : 0 < U := by rw [← he]; positivity
  have hd : δ/2 ≤ U := by
    rw [← he]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk)
  have ha : 0 < A := by rw [hA]; positivity
  have hAU : A ≤ U := by
    rw [hA,← he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine le_trans (b := K) ?_ (by nlinarith)
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hr2 := pow_le_pow_left₀ hr hrD 2
  have hF : E-b ≤ U/2 := by
    rw [hU]
    linarith only [hinit,mul_le_mul_of_nonneg_left hr2 hL.le,mul_nonneg hL.le (sq_nonneg D)]
  have hx : |b+δ/2-(E+A)| ≤ 2*U := by rw [abs_le]; constructor <;> linarith
  have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx2
  have hy : (b+δ/2-(E+A))^2/U^2 ≤ 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hx2])
  linarith only [hy,mul_le_mul_of_nonneg_left hr2 hl.le]

theorem basic_spec (o : V d) (hd : n = Fintype.card d)
    (hn1 : 1 ≤ n) (hL : 0 ≤ L) (hδ : 0 < δ) (hD : ‖o-x‖ ≤ D)
    (hK : 0 ≤ K) (hK2 : K^2 = (2*L)*D^2/(δ/2))
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ z y, ‖G z - G y‖ ≤ L*‖z-y‖)
    (hmin : ∀ z, f x ≤ f z) (hinit : f o ≤ f x + L/2*‖o-x‖^2) :
    f (basic f o n D L δ K).1 - f x ≤ δ := by
  let U := (2*L)*D^2
  let A := n*K/(n+K)*(δ/2)
  let l := C / (D^2/n + A/(2*L))
  have hn : 0 < n := by linarith
  by_cases hu : 1 ≤ K
  · have hk : 0 < K := by linarith
    have hU : 0 < U := by
      unfold U
      rw [← (eq_div_iff (by positivity)).mp hK2]
      positivity
    have hp : 0 < L := lt_of_le_of_ne hL (by
      intro he
      simp [U,← he] at hU)
    have hDp : 0 < D := lt_of_le_of_ne ((norm_nonneg _).trans hD) (by
      intro he
      simp [U,← he] at hU)
    have hA : 0 < A := by unfold A; positivity
    have hl : 0 < l := by unfold l C; positivity
    have ht : 0 < l ∧ 0 < U ∧ 0 ≤ A ∧ 1 ≤ K := ⟨hl,hU,hA.le,hu⟩
    rw [basic,dif_pos ht]
    have hq := vertical_bound hn hl hp hδ hu hK2 rfl (show A = _ from rfl)
      (norm_nonneg _) hD (hmin o) hinit
    refine accurate o x hd hδ hp hn1 hk hDp hD rfl hK2 (show A = _ from rfl)
      (show l = _ from rfl) hq hf hc hg (budget n K) 0 (start hl hU hA.le)
      o (f o) (by omega) (by simp) ?_ ?_ le_rfl
    · simpa only [Nat.cast_zero,mul_zero] using start_live (d:=d) hl hU hA.le
    · exact ⟨rfl,rfl,rfl,fun p => by rw [start_h]; ring,fun i => i.elim⟩
  · rw [basic,dif_neg (fun h => hu h.2.2.2)]
    change f o - f x ≤ δ
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2) hL
    have hb : (2*L)*D^2/(δ/2) ≤ 1 := by rw [← hK2]; nlinarith
    linarith only [hδ,ha,hinit,(div_le_iff₀ (by positivity : 0 < δ/2)).mp hb]

theorem double_cost (hn : 0 < n) (hk : 0 ≤ K) :
    cost n (2*K) ≤ 2 * cost n K := by
  have h1 : 1 + (2*K)/n ≤ (1 + K/n)^2 := by
    rw [mul_div_assoc]
    nlinarith only [sq_nonneg (K/n)]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow,Nat.cast_ofNat] at h2
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left h2 hn.le]

def scale (n : ℝ) := (2*factor+1)*(n+2)

theorem scale_pos (hn : 0 < n) : 0 < scale n := by
  have := factor_pos
  unfold scale
  positivity

theorem basic_bound (f : V d → ℝ) (o : V d)
    (hn : 0 < (Fintype.card d : ℝ)) (hK : 0 ≤ K) :
    ((basic f o (Fintype.card d) D L δ (2*K)).2:ℝ) ≤
      scale (Fintype.card d) * (1+cost (Fintype.card d) K) := by
  have hc := cost_nonneg hn hK
  have hf := factor_pos
  dsimp only [basic]
  split
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    have hb : (budget (Fintype.card d) (2*K):ℝ) ≤
        factor*(1+cost (Fintype.card d) (2*K)) := budget_le hn (by positivity)
    have hd := double_cost hn hK
    have h1 : (budget (Fintype.card d) (2*K):ℝ) ≤ 2*factor*(1+cost (Fintype.card d) K) := by
      linarith only [hb,hf,mul_le_mul_of_nonneg_left hd hf.le]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (Fintype.card d:ℝ)+2)
    unfold scale
    linarith only [h2,hn,hc,mul_nonneg hn.le hc]
  · have := scale_pos hn
    simp only [Nat.cast_zero]; positivity

theorem smooth (hf : ∀ z, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ z y, ‖G z - G y‖ ≤ L*‖z-y‖)
    (hn : 1 ≤ (Fintype.card d:ℝ)) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hmin : ∀ z, f x ≤ f z) (o : V d) (hD : ‖o-x‖ ≤ D) :
    let p := plain f o D L δ
    f p.1 - f x ≤ δ ∧ (p.2:ℝ) ≤ scale (Fintype.card d)*
      (1+cost (Fintype.card d) (D*Real.sqrt (L/δ))) := by
  have hd := (norm_nonneg _).trans hD
  have hk : 0 ≤ D*Real.sqrt (L/δ) := by positivity
  have he : (2*(D*Real.sqrt (L/δ)))^2 = (2*L)*D^2/(δ/2) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hz : G x = 0 := by
    rcases hL.eq_or_lt with h|h
    · have h1 := (hmin _).trans (Acceleration.upper hf hg x (-G x))
      rw [inner_neg_right,real_inner_self_eq_norm_sq,← h] at h1
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (G x)])
    · exact Near.stationary hf hg h hmin
  refine ⟨basic_spec o rfl hn hL hδ hD (by positivity) he hf hc hg hmin ?_,
    basic_bound _ _ (by linarith) hk⟩
  simpa only [hz,inner_zero_left,add_zero,add_sub_cancel] using Acceleration.upper hf hg x (o-x)

end Feasibility.Free.Values
