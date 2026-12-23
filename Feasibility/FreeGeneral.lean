import Feasibility.FreeLift
import Feasibility.ReductionsErrorBudget

/-! # Terminal comparison for arbitrary positive A with the weaker cut margin -/
noncomputable section
namespace Feasibility.Free.Lift
open Determinant Endpoint Edits Matrix Reductions Profile
open scoped Matrix RealInnerProductSpace
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {l U A E F L δ D K n : ℝ} {P : Data (d⊕Unit) ι}

def generalBudget (n U A δ K : ℝ) : ℕ :=
  ⌈100*C/gain*(1+cost n (U/A)+A/δ+Real.log K)⌉₊

theorem generalBudget_ge (n U A δ K : ℝ) :
    100*C/gain*(1+cost n (U/A)+A/δ+Real.log K) ≤ (generalBudget n U A δ K:ℝ) :=
  Nat.le_ceil _

theorem generalBudget_le (hn : 0 < n) (hu : 0 < U) (ha : 0 < A) (hδ : 0 < δ)
    (hk : 1 ≤ K) :
    (generalBudget n U A δ K:ℝ) ≤
      (100*C/gain+1)*(1+cost n (U/A)+A/δ+Real.log K) := by
  have hc : 0 ≤ cost n (U/A) := le_trans (by positivity) (sandwich hn (by positivity)).1
  have ht := Real.log_nonneg hk
  have hf : 0 < 100*C/gain := by norm_num [C,gain]
  have h := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 100*C/gain*(1+cost n (U/A)+A/δ+Real.log K))
  unfold generalBudget
  linarith only [h,hc,ht,div_pos ha hδ]

theorem general_compare (o x : V d) (b : ℝ)
    (hs : Shape P (target o x (b+δ/2-E)) l U A E F (2*L) (δ/2))
    (hd : n = Fintype.card d) (hδ : 0 < δ) (hL : 0 < L)
    (hn1 : 1 ≤ n) (hK : 1 ≤ K) (hT : Fintype.card ι ≤ generalBudget n U A δ K)
    (hU : U = L*D^2) (hK2 : U = K^2*δ) (hA : 0 < A)
    (hl : l = C/(D^2/n+A/L))
    (hq : (l*‖o-x‖^2+(b+δ/2-E)^2/U^2)/2 ≤ l*D^2/2+2)
    (hbad : b+δ < F) :
    let v := target o x (b+δ/2-E)
    P.ok v ∧ δ/2 ≤ P.h v ∧ P.value v < gain*generalBudget n U A δ K := by
  have hn : 0 < n := by linarith
  have hk : 0 < K := by linarith
  obtain ⟨hl',hu,ha,hh,hr⟩ := hs
  let v := target o x (b+δ/2-E)
  choose G hG hrow using hr
  have he : P.M = liftedNormals G := funext hG
  have hh' : δ/2 ≤ P.h v := by
    rw [hh]
    change δ/2 ≤ F-(E+(b+δ/2-E))
    linarith
  have hs' (i : ι) : P.ρ i ≤ P.s v i :=
    (le_add_of_nonneg_right
      (show 0 ≤ δ/2/2 + ‖G i‖ * Real.sqrt (A/(2*L)) by positivity)).trans (hrow i)
  refine ⟨⟨fun i => (P.hρ i).trans_le (hs' i),by linarith⟩,hh',?_⟩
  by_contra! h1
  have h2 := P.for_comparison v hs'
  rw [hl',hu,ha,he,lifted_slacks,volume,cap] at h2
  have hrv : ridgeSq (liftedRidge l U) v = _ := ridge_target o x (b+δ/2-E) l U
  rw [hrv] at h2
  have hcap := Smooth.cap_at_comparison hδ (div_pos hA hδ).le hk hK2
    (div_mul_cancel₀ A hδ.ne').symm hh'
  apply not_lt_of_ge (generalBudget_ge n U A δ K)
  apply Error.general_cutoff (P.s v) G hn hd.symm (Nat.cast_le.mpr hT) Cpos hK hδ hL hA
    gain_eq hK2 hU hl
  · intro i
    rw [show δ/4 = δ/2/2 by ring]
    exact (le_add_of_nonneg_left (P.hρ i).le).trans (hrow i)
  · unfold liftedLog
    rw [mul_div_assoc 2 A δ]
    linarith only [h1,h2,hq,hcap]

theorem general_ceiling (o x : V d) (b : ℝ)
    (hs : Shape P (target o x (b+δ/2-E)) l U A E F (2*L) (δ/2))
    (hd : n = Fintype.card d) (hδ : 0 < δ) (hL : 0 < L)
    (hn1 : 1 ≤ n) (hK : 1 ≤ K) (hT : Fintype.card ι ≤ generalBudget n U A δ K)
    (hU : U = L*D^2) (hK2 : U = K^2*δ) (hA : 0 < A)
    (hl : l = C/(D^2/n+A/L))
    (hq : (l*‖o-x‖^2+(b+δ/2-E)^2/U^2)/2 ≤ l*D^2/2+2)
    (hb : P.live (gain*generalBudget n U A δ K)) : F ≤ b+δ := by
  by_contra! hbad
  obtain ⟨ho,_,hv⟩ := general_compare o x b hs hd hδ hL hn1 hK hT hU hK2 hA hl hq hbad
  exact not_lt_of_ge (hb.2 _ ho) hv

/-- Fixed public safety scale. -/
def ratioLimit (N : ℕ) : ℝ := 2+1024*gain*N/penalty

theorem floor_cap {y : (d⊕Unit) → ℝ} {j N : ℕ} (hb : P.live (gain*j)) (hy : P.ok y) (hh : δ/2 ≤ P.h y)
    (hv : P.value y < gain*N) :
    δ/2 ≤ ratioLimit N * P.h P.pick := by
  have hx := P.picked hb
  have hp := hx.1.2
  have hm := (le_abs_self _).trans (P.controls P.pick y hx.1).2
  unfold rel at hm
  have hg : 0 < gain := by norm_num [gain]
  have hc : 0 < penalty := by norm_num [penalty]
  have hd : P.dist P.pick y ≤ 1+1024*gain*N/penalty := by
    rcases le_total (P.dist P.pick y) (1/2) with h|h
    · linarith only [h,show 0 ≤ 1024*gain*N/penalty by positivity]
    have h1 := far h (P.growth P.pick y hx hy)
    have h2 := (show 0 ≤ gain*j by positivity).trans (hb.2 _ hx.1)
    have h3 : P.dist P.pick y ≤ 1024*gain*N/penalty := by
      rw [le_div_iff₀ hc]
      linarith only [h1,h2,hv,hg]
    linarith
  exact hh.trans ((div_le_iff₀ hp).mp (by unfold ratioLimit; linarith only [hd,hm]))

theorem small_error {h : ℝ} {N : ℕ} {τ : ℝ} (hδ : 0 < δ) (hp : 0 < h) (ha : 0 < A)
    (hl : δ/2 ≤ ratioLimit N*h) (ht : τ ≤ δ^2/(8*A*ratioLimit N)) :
    A/h * τ ≤ δ/4 := by
  have hm : 0 < ratioLimit N := by unfold ratioLimit gain penalty; positivity
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A/h)).trans
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ A*δ by positivity)]

end Feasibility.Free.Lift
