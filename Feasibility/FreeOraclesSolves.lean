import Feasibility.FreeOraclesPolicy
import Feasibility.FreeOraclesAudit
import Feasibility.LipschitzClass

/-! # Instantiating the lower-bound solver predicates

A single deterministic policy is reused on every tape. The success set is
the entire probability space and the per-input cost is constant on tapes.
The unrestricted upper bounds themselves hold on the larger classes in
FreeOracles and FreeOraclesFinal, including negative separation outcomes.
-/
noncomputable section
namespace Feasibility.Free
open Disclosure.Simulation MeasureTheory Profile
open scoped RealInnerProductSpace
variable {n : ℕ} {R D r G μ δ Q : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  (ν : Measure Ω) [IsProbabilityMeasure ν]

abbrev E (n : ℕ) := V (Fin n)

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
    ∃ p : Separation.Program (E n), Separation.Solves ν (fun _ => p) D r
      (factor*(1+cost n (D^2/r^2))) := by
  have hp : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  obtain ⟨t,ht⟩ := (separation_access (0 : E n) D r).plan
  refine ⟨t.program,?_⟩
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

theorem box_solves (hn : 0 < n) (hr : 0 < r) (hR : r ≤ R) :
    ∃ p : Separation.Program (E n), Separation.Box.Solves ν (fun _ => p) R r
      (factor*(1+n*Real.log (1+((R-r)/r)^2))) := by
  obtain ⟨t,ht⟩ := (separation_access (0 : E n) (Reductions.Box.radius n R r) r).plan
  refine ⟨t.program,?_⟩
  intro O ho
  obtain ⟨hg,hc⟩ := box hn hr hR (valid_of_reject O ho.reject) ho.box
  apply fixed_wins ν (t:=t) O
  · rw [ht]
    rcases hg with h | ⟨_,h⟩
    · exact h
    · exact False.elim (h ho.ball)
  · rw [ht]
    exact hc

abbrev SolverPlan (n : ℕ) (D : ℝ) :=
  Plan (fun x : E n => ‖x‖ ≤ D) (ℝ × E n) (E n)

theorem lipschitz_solves (hn : 0 < n) (D : ℝ) (hG : 0 ≤ G) (hδ : 0 < δ) :
    ∃ t : SolverPlan n D, LipschitzLower.Solves ν (fun _ => Plan.policy) (fun _ => t)
      0 G D δ (4*factor*(1+cost n ((G*D/δ)^2))) := by
  have hp : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  obtain ⟨t,ht⟩ := (ordinary_access (d:=Fin n) D G δ).plan
  refine ⟨t,?_⟩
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
    ∃ t : SolverPlan n D, LipschitzLower.Solves ν (fun _ => Plan.policy) (fun _ => t)
      μ G D δ (200*factor*(1+cost n (min ((G*D/δ)^2) (G^2/(μ*δ))))) := by
  have hp : 0 < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  obtain ⟨t,ht⟩ := (strong_access (d:=Fin n) D G μ δ).plan
  refine ⟨t,?_⟩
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

end Feasibility.Free
