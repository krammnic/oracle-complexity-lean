import Feasibility.HistoryModel

/-! # Smooth minimax bounds over measurable finite-history strategies

The input is directly a measurable value-gradient map on Euclidean space.
The public initial point is the origin. No finite family or prescribed
form of the function is required. -/

noncomputable section
namespace Feasibility.History
open MeasureTheory Profile Disclosure.Simulation

/-- All smooth inputs with the specified curvature, initial radius and accuracy. -/
def smoothClass (n : ℕ) (μ L D δ : ℝ)
    (F : Query.Space n → ℝ × Query.Space n) (good : Query.Space n → Prop) : Prop :=
  let f := fun x => (F x).1
  let g := fun x => (F x).2
  Measurable F ∧ ∃ y : Query.Space n, ‖y‖ ≤ D ∧ (∀ x, f y ≤ f x) ∧
    ConvexOn ℝ Set.univ (fun x => f x - μ/2 * ‖x‖^2) ∧
    (∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    (∀ x z, ‖g x - g z‖ ≤ L * ‖x-z‖) ∧
    (∀ x, good x ↔ f x - f y ≤ δ)

variable {n : ℕ} {D L μ δ : ℝ}

/-- The extra measurability clause is automatic for every smooth objective. -/
theorem smoothClass.of_function {f : Query.Space n → ℝ} {g : Query.Space n → Query.Space n}
    {y : Query.Space n} (hL : 0 ≤ L) (hy : ‖y‖ ≤ D) (hm : ∀ x, f y ≤ f x)
    (hc : ConvexOn ℝ Set.univ (fun x => f x - μ/2 * ‖x‖^2))
    (hd : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x z, ‖g x - g z‖ ≤ L * ‖x-z‖) :
    smoothClass n μ L D δ (fun x => (f x,g x)) (fun x => f x - f y ≤ δ) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hl : LipschitzWith ⟨L,hL⟩ g := lipschitzWith_iff_norm_sub_le.mpr hg
  exact ⟨hf.measurable.prodMk hl.continuous.measurable,y,hy,hm,hc,hd,hg,fun _ => Iff.rfl⟩

theorem smoothClass.good_measurable {F : Query.Space n → ℝ × Query.Space n}
    {good : Query.Space n → Prop} (h : smoothClass n μ L D δ F good) :
    MeasurableSet {x | good x} := by
  obtain ⟨hF,y,_,_,_,_,_,hg⟩ := h
  simp only [hg]
  exact measurableSet_le (hF.fst.sub measurable_const) measurable_const

theorem smoothClass.of_smooth {m S : ℕ}
    {O : Oracle m S (Query.Space n) (ℝ × Query.Space n)} {θ : World m S}
    (h : Smooth O θ μ L D δ) (hL : 0 ≤ L) :
    smoothClass n μ L D δ (O.reply θ) (O.good θ) :=
  ⟨Free.smooth_measurable h hL, h⟩

private theorem smooth_strategy (hn : 0 < n) (hD : 0 ≤ D) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ algorithm : Query.Solver n, MeasurableQuery.Strategy (fun _ => True) algorithm ∧
    ∀ F good, smoothClass n 0 L D δ F good →
      good (algorithm F).1 ∧
      1 + ((algorithm F).2 : ℝ) ≤ Query.upper * (1 + cost n (D*Real.sqrt (L/δ))) := by
  obtain ⟨algorithm,_,hs,h⟩ := MeasurableQuery.smooth hn 0 hD hL hδ
  refine ⟨algorithm,hs,?_⟩
  rintro F good ⟨_,y,hy,hm,hc,hd,hg,hok⟩
  simp only [zero_div, zero_mul, sub_zero] at hc
  obtain ⟨hgap,hcount⟩ := h (fun x => (F x).1) (fun x => (F x).2) y hd hc hg hm
    (by rwa [zero_sub,norm_neg])
  exact ⟨(hok _).mpr hgap,hcount⟩

private theorem strong_strategy (hn : 0 < n) (hD : 0 ≤ D) (hμ : 0 < μ)
    (hr : 2 ≤ L/μ) (hδ : 0 < δ) :
    ∃ algorithm : Query.Solver n, MeasurableQuery.Strategy (fun _ => True) algorithm ∧
    ∀ F good, smoothClass n μ L D δ F good →
      good (algorithm F).1 ∧
      1 + ((algorithm F).2 : ℝ) ≤ Query.upper *
        (1 + cost (min (n:ℝ) (Real.sqrt (L/μ))) (D*Real.sqrt (L/δ))) := by
  obtain ⟨algorithm,_,hs,h⟩ := MeasurableQuery.smooth_strong hn 0 hD hμ hr hδ
  refine ⟨algorithm,hs,?_⟩
  rintro F good ⟨_,y,hy,hm,hc,hd,hg,hok⟩
  obtain ⟨hgap,hcount⟩ := h (fun x => (F x).1) (fun x => (F x).2) y hd hc hg hm
    (by rwa [zero_sub,norm_neg])
  exact ⟨(hok _).mpr hgap,hcount⟩

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

private theorem smooth_policy {Q : ℝ} (hL : 0 ≤ L)
    (hq : Q ∈ budgets ν (fun _ => True) (smoothClass n μ L D δ)) :
    ∃ (H : Type) (P : Ω → Policy (Query.Space n) (ℝ × Query.Space n) H) (h : Ω → H),
      SolvesSmooth ν P h Q μ L D δ := by
  obtain ⟨H,P,h,hr⟩ := toPolicy hq
  refine ⟨H,P,h,?_⟩
  intro m S O θ ho
  have hc := smoothClass.of_smooth ho hL
  exact hr O θ hc.good_measurable ⟨O.good θ,hc,fun _ => id⟩

variable (ν) in
theorem smooth (hn : 0 < n) (hD : 0 ≤ D) (hL : 0 ≤ L) (hδ : 0 < δ) :
    Minimax.matchesRate (budgets ν (fun _ => True) (smoothClass n 0 L D δ))
      n (D*Real.sqrt (L/δ)) := by
  refine compare (by exact_mod_cast hn) (by positivity) (smooth_strategy hn hD hL hδ) ?_
  intro Q hQ
  obtain ⟨H,P,h,hs⟩ := smooth_policy hL hQ
  linarith only [Theorem24.smooth hn hD hL hδ hQ.1 hs,hQ.1]

variable (ν) in
theorem smooth_strong (hn : 0 < n) (hD : 0 ≤ D) (hμ : 0 < μ) (hr : 2 ≤ L/μ)
    (hδ : 0 < δ) :
    Minimax.matchesRate (budgets ν (fun _ => True) (smoothClass n μ L D δ))
      (min (n:ℝ) (Real.sqrt (L/μ))) (D*Real.sqrt (L/δ)) := by
  have hL : 0 < L := by linarith [(le_div_iff₀ hμ).mp hr]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine compare (lt_min hp (by positivity)) (by positivity) (strong_strategy hn hD hμ hr hδ) ?_
  intro Q hQ
  obtain ⟨H,P,h,hs⟩ := smooth_policy hL.le hQ
  exact Theorem24.smooth_strong hn hD hμ hr hδ hQ.1 hs

end Feasibility.History
