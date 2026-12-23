import Feasibility.MeasurableQuery
import Feasibility.FreeOraclesSolves
import Feasibility.FreeSmoothSolves

/-! # Measurable deterministic witnesses in the lower-bound families

Each policy is constant in the tape, and each theorem below additionally
certifies its jointly measurable decisions on the entire history space.
-/
noncomputable section
namespace Feasibility.MeasurableSolves
open Free Disclosure.Simulation MeasureTheory Profile
open scoped RealInnerProductSpace
variable {n : ℕ} {D r G L μ δ Q : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  (ν : Measure Ω) [IsProbabilityMeasure ν]

private theorem valid_of_reject (O : E n → Option (E n))
    (hr : ∀ x a, O x = some a → ‖a‖ = 1 ∧ ∀ y, O y = none → 0 ≤ ⟪a,y-x⟫) :
    valid {x | O x = none} O := by
  intro q
  cases h : O q with
  | none => exact Or.inl ⟨rfl,h⟩
  | some a => exact Or.inr ⟨a,rfl,hr _ _ h⟩

private theorem fixed_wins {t : Plan (fun _ : E n => True) (Option (E n)) (Option (E n))}
    (O : E n → Option (E n)) (hg : ∃ x, (t.eval O).1 = some x ∧ O x = none)
    (hc : ((t.eval O).2 : ℝ) ≤ Q) :
    ∃ (A : Set Ω) (N : Ω → ℕ),
      MeasurableSet A ∧ Integrable (fun ω => (N ω : ℝ)) ν ∧ 2/3 ≤ ν.real A ∧
      (∫ ω, (N ω : ℝ) ∂ν) ≤ Q ∧ (∀ᵐ ω ∂ν, ω ∈ A → Separation.Wins O t.program [] (N ω)) := by
  exact ⟨Set.univ,fun _ => (t.eval O).2,MeasurableSet.univ,integrable_const _,by norm_num,
    by simpa using hc,Filter.Eventually.of_forall (fun _ _ => t.wins O hg)⟩

theorem separation_solves (hn : 0 < n) (D : ℝ) (hr : 0 < r) :
    ∃ p : Separation.Program (E n), Measurable (fun z : Ω × List (Option (E n)) => p z.2) ∧
      Separation.Solves ν (fun _ => p) D r
      (factor*(1+cost n (D^2/r^2))) := by
  have hp : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  obtain ⟨t,hj,ht⟩ := (separation_adaptive (0 : E n) D r).plan
  refine ⟨t.program,(hj.comp (show Measurable (fun _ : Ω => ()) from measurable_const)).program,?_⟩
  intro O ho
  obtain ⟨hg,hc⟩ := separation (valid_of_reject O ho.reject) 0 D hp hr
  apply fixed_wins ν (t:=t) O
  · rw [ht]
    rcases hg with h | ⟨_,h⟩
    · exact h
    · obtain ⟨z,hz,hb⟩ := ho.ball
      exact False.elim (h ⟨z,by rwa [sub_zero],hb⟩)
  · rw [ht]
    rw [Fintype.card_fin] at hc
    exact hc

theorem lipschitz_solves (hn : 0 < n) (D : ℝ) (hG : 0 ≤ G) (hδ : 0 < δ) :
    ∃ t : SolverPlan n D, ObservablePolicy (fun q => ‖q‖ ≤ D)
      (fun _ : Ω => Plan.policy) (fun _ => t) ∧
      LipschitzLower.Solves ν (fun _ => Plan.policy) (fun _ => t)
      0 G D δ (4*factor*(1+cost n ((G*D/δ)^2))) := by
  have hp : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  obtain ⟨t,hj,ht⟩ := (ordinary_adaptive (d:=Fin n) D G δ).plan
  refine ⟨t,(hj.comp (show Measurable (fun _ : Ω => ()) from measurable_const)).policy,?_⟩
  intro m S O θ hO
  obtain ⟨y,hy,_,_,hs,hl,_,_,hok⟩ := hO
  let f := fun x => (O.reply θ x).1
  have hf : Reductions.Regular f G D :=
    fun x z hx hz => (le_abs_self _).trans (hl x z hx hz)
  have he : exactOracle f D (O.reply θ) :=
    fun x _ => ⟨rfl,fun z _ => hs x z⟩
  obtain ⟨_,hg,hc⟩ := lipschitz he hf hy hp hG hδ
  rw [Fintype.card_fin] at hc
  apply Plan.per_input ν t O θ
  · rw [ht]
    exact (hok _).mpr hg
  · rw [ht]
    exact hc

theorem strong_lipschitz_solves (hn : 0 < n) (hμ : 0 < μ) (hG : 0 < G)
    (hcond : μ*D ≤ G/2) (hδ : 0 < δ) :
    ∃ t : SolverPlan n D, ObservablePolicy (fun q => ‖q‖ ≤ D)
      (fun _ : Ω => Plan.policy) (fun _ => t) ∧
      LipschitzLower.Solves ν (fun _ => Plan.policy) (fun _ => t)
      μ G D δ (200*factor*(1+cost n (min ((G*D/δ)^2) (G^2/(μ*δ))))) := by
  have hp : 0 < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  obtain ⟨t,hj,ht⟩ := (strong_adaptive (d:=Fin n) D G μ δ).plan
  refine ⟨t,(hj.comp (show Measurable (fun _ : Ω => ()) from measurable_const)).policy,?_⟩
  intro m S O θ hO
  obtain ⟨y,hy,hmin,hconv,hs,hl,_,_,hok⟩ := hO
  let f := fun x => (O.reply θ x).1
  have hf : Reductions.Regular f G D :=
    fun x z hx hz => (le_abs_self _).trans (hl x z hx hz)
  have he : exactOracle f D (O.reply θ) :=
    fun x _ => ⟨rfl,fun z _ => hs x z⟩
  have hcv : Convex ℝ {x : E n | ‖x‖ ≤ D} := by
    simpa [Metric.closedBall] using convex_closedBall (0 : E n) D
  obtain ⟨_,hg,hc⟩ := strong_lipschitz he hf hy
    (hconv.subset (Set.subset_univ _) hcv) (fun u _ => hmin u) hμ hG hcond hδ hp
  apply Plan.per_input ν t O θ
  · rw [ht]
    exact (hok _).mpr hg
  · rw [ht]
    simpa only [Fintype.card_fin] using hc

open Free.Lift

theorem smooth_solves (hn : 0 < n) (D : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ t : SmoothPlan n, ObservablePolicy (fun _ => True)
      (fun _ : Ω => Plan.policy) (fun _ => t) ∧
      SolvesSmooth ν (fun _ => Plan.policy) (fun _ => t)
      ((factor+1)*(1+cost n (D*Real.sqrt (L/δ)))) 0 L D δ := by
  have hp : 1 ≤ (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  obtain ⟨t,hj,ht⟩ := (Lift.plain_adaptive (o := fun _ : Unit => (0 : V (Fin n)))
    measurable_const D L δ).plan
  refine ⟨t,(hj.comp (show Measurable (fun _ : Ω => ()) from measurable_const)).policy,?_⟩
  intro m S O θ hO
  obtain ⟨y,hy,hmin,hconv,hder,hgrad,hok⟩ := hO
  simp only [zero_div,zero_mul,sub_zero] at hconv
  obtain ⟨hg,hc⟩ := smooth (D:=D) hder hconv hgrad hp hL hδ hmin 0 (by rw [zero_sub,norm_neg]; exact hy)
  rw [Fintype.card_fin] at hc
  apply Plan.per_input ν t O θ
  · rw [ht]
    exact (hok _).mpr hg
  · rw [ht]
    exact hc

theorem strong_smooth_solves (hn : 0 < n) (D : ℝ) (hμ : 0 < μ)
    (hr : 1 ≤ L/μ) (hδ : 0 < δ) :
    ∃ t : SmoothPlan n, ObservablePolicy (fun _ => True)
      (fun _ : Ω => Plan.policy) (fun _ => t) ∧
      SolvesSmooth ν (fun _ => Plan.policy) (fun _ => t)
      ((factor+1)*(1+cost (min (n:ℝ) (Real.sqrt (L/μ))) (D*Real.sqrt (L/δ)))) μ L D δ := by
  have hp : 1 ≤ (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  have hL : 0 < L := hμ.trans_le ((one_le_div hμ).mp hr)
  obtain ⟨t,hj,ht⟩ := (Lift.strong_adaptive (o := fun _ : Unit => (0 : V (Fin n)))
    measurable_const D L μ δ).plan
  refine ⟨t,(hj.comp (show Measurable (fun _ : Ω => ()) from measurable_const)).policy,?_⟩
  intro m S O θ hO
  obtain ⟨y,hy,hmin,hconv,hder,hgrad,hok⟩ := hO
  obtain ⟨hg,hc⟩ := strong_smooth (D:=D) hder hconv hgrad hp hL hμ hr hδ hmin 0
    (by rw [zero_sub,norm_neg]; exact hy)
  rw [Fintype.card_fin] at hc
  apply Plan.per_input ν t O θ
  · rw [ht]
    exact (hok _).mpr hg
  · rw [ht]
    exact hc

end Feasibility.MeasurableSolves
