import Feasibility.HistoryModel

/-! # Randomized history strategies on a closed Euclidean ball

The objective and supporting slope are the two components of a single
measurable reply. Analytic hypotheses are local to the ball. A successful
output must be feasible even on paths where the queried values would
also have defined an objective outside the ball. -/

noncomputable section
namespace Feasibility.History
open Disclosure.Simulation MeasureTheory Profile Query

variable {m S n : ℕ} {D G δ μ Q : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- Ordinary convexity is the special case `μ = 0`. In either case
the comparison point minimizes the objective over the closed ball. -/
def lipClass (n : ℕ) (μ G D δ : ℝ) (F : Space n → ℝ × Space n)
    (good : Space n → Prop) : Prop :=
  let f := fun x => (F x).1
  Measurable F ∧ Free.exactOracle f D F ∧ Reductions.Regular f G D ∧
  ConvexOn ℝ {x | ‖x‖ ≤ D} (fun x => f x - μ/2 * ‖x‖^2) ∧
  ∃ y, ‖y‖ ≤ D ∧ (∀ x, ‖x‖ ≤ D → f y ≤ f x) ∧
    ∀ x, good x ↔ ‖x‖ ≤ D ∧ f x - f y ≤ δ

/-- A reply specified and measurable only on legal points admits a
total representative in the class. The objective outside the ball is
arbitrary, and the success predicate stays unchanged. -/
theorem lipClass.of_ball {F : {x : Space n // ‖x‖ ≤ D} → ℝ × Space n}
    {f : Space n → ℝ} {good : Space n → Prop} {y : Space n}
    (hF : Measurable F)
    (he : ∀ q hq, (F ⟨q,hq⟩).1 = f q ∧ Reductions.Supports f D q (F ⟨q,hq⟩).2)
    (hf : Reductions.Regular f G D)
    (hc : ConvexOn ℝ {x | ‖x‖ ≤ D} (fun x => f x - μ/2 * ‖x‖^2))
    (hy : ‖y‖ ≤ D) (hm : ∀ x, ‖x‖ ≤ D → f y ≤ f x)
    (hg : ∀ x, good x ↔ ‖x‖ ≤ D ∧ f x - f y ≤ δ) :
    ∃ J, lipClass n μ G D δ J good ∧ ∀ x hx, J x = F ⟨x,hx⟩ := by
  let B := {x : Space n | ‖x‖ ≤ D}
  have hb : MeasurableSet B := measurableSet_le measurable_id.norm measurable_const
  classical
  let J := fun x => if h : x ∈ B then F ⟨x,h⟩ else 0
  have hj : ∀ x (hx : ‖x‖ ≤ D), J x = F ⟨x,hx⟩ := fun _ hx => dif_pos hx
  have hv : ∀ x, ‖x‖ ≤ D → (J x).1 = f x := by
    intro x hx
    rw [hj x hx]
    exact (he x hx).1
  refine ⟨J,⟨Measurable.dite hF (measurable_const (a := 0)) hb,?_,?_,?_,y,hy,?_,?_⟩,hj⟩
  · intro q hq
    refine ⟨rfl,?_⟩
    intro z hz
    dsimp only
    rw [hv q hq,hv z hz,hj q hq]
    exact (he q hq).2 z hz
  · intro x z hx hz
    dsimp only
    rw [hv x hx,hv z hz]
    exact hf x z hx hz
  · exact hc.congr (fun x hx => by simp only [hv x hx])
  · intro x hx
    dsimp only
    rw [hv y hy,hv x hx]
    exact hm x hx
  · intro x
    rw [hg x]
    exact and_congr_right (fun hx => by simp only [hv y hy,hv x hx])

theorem lipClass.good_measurable {F : Space n → ℝ × Space n} {good : Space n → Prop}
    (h : lipClass n μ G D δ F good) : MeasurableSet {x | good x} := by
  obtain ⟨hF,_,_,_,_,_,_,hg⟩ := h
  simp only [hg,Set.setOf_and]
  exact (measurableSet_le measurable_id.norm measurable_const).inter
    (measurableSet_le (hF.fst.sub measurable_const) measurable_const)

/-- Every hard input remains eligible. The history model also checks
feasibility, which can only make its success criterion stricter. -/
theorem lipClass.of_admissible {O : Oracle m S (Space n) (ℝ × Space n)} {θ : World m S}
    (h : LipschitzLower.Admissible O θ μ G D δ) :
    lipClass n μ G D δ (O.reply θ) (fun x => ‖x‖ ≤ D ∧ O.good θ x) := by
  have hm := Free.lip_measurable h
  obtain ⟨y,hy,hmin,hconv,hs,hl,_,_,hok⟩ := h
  have hcv : Convex ℝ {x : Space n | ‖x‖ ≤ D} := by
    simpa [Metric.closedBall] using convex_closedBall (0 : Space n) D
  refine ⟨hm,fun x _ => ⟨rfl,fun z _ => hs x z⟩,
    fun x z hx hz => (le_abs_self _).trans (hl x z hx hz),
    hconv.subset (Set.subset_univ _) hcv,y,hy,fun x _ => hmin x,?_⟩
  exact fun x => and_congr_right (fun _ => hok x)

private theorem lip_to_policy {ν : Measure Ω} [IsProbabilityMeasure ν]
    (hq : Q ∈ budgets ν (fun q => ‖q‖ ≤ D) (lipClass n μ G D δ)) :
    ∃ (H : Type) (P : Ω → Policy (Space n) (ℝ × Space n) H) (h : Ω → H),
      LipschitzLower.Solves ν P h μ G D δ Q := by
  obtain ⟨H,P,h,hs⟩ := toPolicy hq
  refine ⟨H,P,h,?_⟩
  intro m S O θ ho
  exact hs O θ (Free.lip_good_measurable ho)
    ⟨_,lipClass.of_admissible ho,fun _ hx => hx.2⟩

variable (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem lipschitz (hn : 0 < n) (hD : 0 ≤ D) (hG : 0 ≤ G) (hδ : 0 < δ) :
    Minimax.matchesRate (budgets ν (fun q => ‖q‖ ≤ D) (lipClass n 0 G D δ))
      n ((G*D/δ)^2) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  refine compare hp (sq_nonneg _) ?_ ?_
  · obtain ⟨g,_,hg,hs⟩ := MeasurableQuery.lipschitz hn D hG hδ
    refine ⟨g,hg,?_⟩
    rintro F good ⟨_,he,hf,_,y,hy,_,hok⟩
    obtain ⟨ha,hb,hc⟩ := hs _ F y he hf hy
    exact ⟨(hok _).mpr ⟨ha,hb⟩,hc⟩
  · intro Q hQ
    obtain ⟨_,_,_,hs⟩ := lip_to_policy hQ
    linarith only [Theorem24.lipschitz hn hD hG hδ hQ.1 hs,hQ.1]

theorem lipschitz_strong (hn : 0 < n) (hμ : 0 < μ) (hD : 0 < D)
    (hd : μ*D ≤ G/2) (hδ : 0 < δ) :
    Minimax.matchesRate (budgets ν (fun q => ‖q‖ ≤ D) (lipClass n μ G D δ))
      n (min ((G*D/δ)^2) (G^2/(μ*δ))) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  refine compare hp (le_min (sq_nonneg _) (by positivity)) ?_ ?_
  · obtain ⟨g,_,hg,hs⟩ := MeasurableQuery.lipschitz_strong hn hμ hD hd hδ
    refine ⟨g,hg,?_⟩
    rintro F good ⟨_,he,hf,hconv,y,hy,hmin,hok⟩
    obtain ⟨ha,hb,hc⟩ := hs _ F y he hf hy hconv hmin
    exact ⟨(hok _).mpr ⟨ha,hb⟩,hc⟩
  · intro Q hQ
    obtain ⟨_,_,_,hs⟩ := lip_to_policy hQ
    linarith only [Theorem24.lipschitz_strong hn hμ hD hd hδ hQ.1 hs,hQ.1]

end Feasibility.History
