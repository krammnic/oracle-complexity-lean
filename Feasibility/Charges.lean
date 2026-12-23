import Feasibility.Averaging
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Cost and probability implications used in Appendices E and F. These
are downstream of the hard-instance constructions. In particular, they
do not assume that a dimension argument about polynomial tests has
already been formalized. Every needed run property is a hypothesis.
-/
noncomputable section
namespace Feasibility.Charges
open Finset MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every completed block pays for at least one of the two limits. -/
theorem blocks {J : ℕ} (T Q : Fin J → ℝ) {d n q : ℝ} (hd : 0 ≤ d)
    (hn : d ≤ n) (ht : ∀ i, 0 ≤ T i) (hq : ∀ i, 0 ≤ Q i)
    (halt : ∀ i, d*q ≤ T i ∨ q ≤ Q i) :
    (J:ℝ) * (d*q) ≤ (∑ i, T i) + n * ∑ i, Q i := by
  have hh (i : Fin J) : d*q ≤ T i + n * Q i := by
    rcases halt i with h|h
    · exact le_add_of_le_of_nonneg h (mul_nonneg (hd.trans hn) (hq i))
    · exact le_add_of_nonneg_of_le (ht i)
        ((mul_le_mul_of_nonneg_left h hd).trans (mul_le_mul_of_nonneg_right hn (hq i)))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum]
    using sum_le_sum (s := univ) (fun i _ => hh i)

/-- Numerical conversion of the block counts to ambient dimension.
The additive charge for the final output test is included. -/
theorem block_rate {d n α l T Q : ℝ} (hn : 0 < n) (hα : 0 < α) (hl : 0 < l)
    (hd : n/4 ≤ d) (hj : 2 ≤ d*l/64) (hq : 2 ≤ α*min d l)
    (hb : (⌊d*l/64⌋₊:ℝ) * (d * (⌊α*min d l⌋₊:ℝ)) ≤ T + n*(Q+1)) :
    α/16384 * n^2 * l * min n l ≤ T + n*Q + n := by
  have hd' : 0 < d := by linarith
  have hf (x : ℝ) (hx : 2 ≤ x) : x/2 ≤ (⌊x⌋₊:ℝ) := by
    linarith only [hx, Nat.lt_floor_add_one x]
  have hm : min n l / 4 ≤ min d l := le_min
    (by linarith only [hd,min_le_left n l]) (by linarith only [hl,min_le_right n l])
  have hj' : n*l/512 ≤ (⌊d*l/64⌋₊:ℝ) := by
    linarith only [hf _ hj,mul_le_mul_of_nonneg_right hd hl.le]
  have hq' : α * min n l / 8 ≤ (⌊α*min d l⌋₊:ℝ) := by
    linarith only [hf _ hq,mul_le_mul_of_nonneg_left hm hα.le]
  have hh := mul_le_mul hj' (mul_le_mul hd hq' (by positivity) hd'.le)
    (by positivity) (by positivity)
  linarith only [hb,hh]

/-- When the allowed call charge is small, at least half the lower
bound has to be spent on scalar steps. -/
theorem scalar_rate {c n A l T Q : ℝ} (hn : 0 < n) (hl : 0 < l) (ha : 0 ≤ A)
    (hlog : Real.log n ≤ l) (hlarge : 4*A ≤ c*min n l)
    (hquery : Q ≤ A*n*(Real.log n+l)) (h : c*n^2*l*min n l ≤ T+n*Q) :
    c/2*n^2*l*min n l ≤ T := by
  linarith only [h, mul_le_mul_of_nonneg_left hquery hn.le,
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ A*n^2 by positivity),
    mul_le_mul_of_nonneg_right hlarge (show 0 ≤ n^2*l by positivity)]

/-- The selected tapes still carry mass 1/6 after all failures are removed.
The success and selection events need not be independent. -/
theorem selected_mass {A B : Set Ω} (ha : MeasurableSet A)
    (hs : 2/3 ≤ μ.real A) (hb : 1/2 ≤ μ.real B) : 1/6 ≤ μ.real (A ∩ B) := by
  have he : B ⊆ Aᶜ ∪ (A ∩ B) := by
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inr ⟨h,hx⟩
    · exact Or.inl h
  have hi := (measureReal_mono (μ := μ) he).trans (measureReal_union_le _ _)
  rw [measureReal_compl ha,show μ.real Set.univ = 1 by simp [Measure.real]] at hi
  linarith

theorem selected_expectation {A B : Set Ω} (ha : MeasurableSet A) (hm : MeasurableSet B)
    (hs : 2/3 ≤ μ.real A) (hb : 1/2 ≤ μ.real B) {work : Ω → ℝ}
    (hi : Integrable work μ) (hn : ∀ x, 0 ≤ work x) {budget : ℝ} (hp : 0 ≤ budget)
    (hw : ∀ x ∈ A ∩ B, budget ≤ work x) : budget/6 ≤ ∫ x, work x ∂μ := by
  have hab := ha.inter hm
  let f := (A ∩ B).indicator (1 : Ω → ℝ)
  have hc : Integrable f μ := (integrable_const _).indicator hab
  have hu : ∀ x, f x * budget ≤ work x := by
    intro x
    by_cases hx : x ∈ A ∩ B
    · simpa only [f, Set.indicator_of_mem hx, Pi.one_apply, one_mul] using hw x hx
    · simpa only [f, Set.indicator,hx,if_false, zero_mul] using hn x
  have hh := integral_mono (hc.mul_const budget) hi hu
  rw [integral_mul_const,show (∫ x, f x ∂μ) = μ.real (A ∩ B) from
    integral_indicator_one hab] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (selected_mass ha hs hb) hp]

/-- One step of the probability calculation before the summed inequality in Appendix F.
The three exceptional events are an early match, private passage and
a fast projection. No independence is assumed. -/
theorem gate_mass {A B U V W P : Set Ω} (ha : MeasurableSet A)
    (hs : 2/3 ≤ μ.real A) (hb : 47/100 ≤ μ.real B)
    (hu : μ.real U ≤ 1/100) (hv : μ.real V ≤ 1/100) (hw : μ.real W ≤ 1/100)
    (hp : ∀ x ∈ A, x ∈ B → x ∉ U → x ∉ V → x ∉ W → x ∈ P) :
    1/10 ≤ μ.real P := by
  have he : B ⊆ Aᶜ ∪ (U ∪ (V ∪ (W ∪ P))) := by
    intro x hx
    by_cases a : x ∈ A
    · right
      by_cases u : x ∈ U
      · exact Or.inl u
      right
      by_cases v : x ∈ V
      · exact Or.inl v
      right
      by_cases w : x ∈ W
      · exact Or.inl w
      exact Or.inr (hp x a hx u v w)
    · exact Or.inl a
  have hh := (measureReal_mono (μ := μ) he).trans (measureReal_union_le _ _)
  rw [measureReal_compl ha,show μ.real Set.univ = 1 by simp [Measure.real]] at hh
  linarith only [hh,hs,hb,hu,hv,hw,measureReal_union_le (μ := μ) U (V ∪ (W ∪ P)),
    measureReal_union_le (μ := μ) V (W ∪ P),measureReal_union_le (μ := μ) W P]

/-- For an enabled, successful and error-free gate, either the gate is
paid for or its level has exceeded the visit cap. The sum of paid
indicators is bounded by the step and call intervals on the very same
execution. The third term comes from charging over-budget levels.
The gate probability bound is the conclusion of gate_mass. -/
theorem sum_gates {S k : ℕ} {t q N l : ℝ} (hN : 0 < N)
    (Q T : Ω → ℝ) (C : Fin S → Ω → ℝ) (P : Fin S → Fin k → Set Ω)
    (pay : Fin S → Fin k → Ω → ℝ)
    (hT : Integrable T μ) (hQ : Integrable Q μ) (hm : ∀ i j, MeasurableSet (P i j))
    (hP : ∀ i j, 1/10 ≤ μ.real (P i j))
    (hc : ∀ i x, 0 ≤ C i x) (hb : ∀ i j x, 0 ≤ pay i j x)
    (hgate : ∀ i j x, x ∈ P i j → C i x ≤ N → 1 ≤ pay i j x)
    (hdisj : ∀ x, (∑ i, ∑ j, pay i j x) ≤ T x/t + (Q x + 1)/q)
    (hwt : ∀ x, (∑ i, C i x) ≤ (Q x + 1)/(1-l^2) + S) :
    (1/10:ℝ)*S*k ≤ (∫ x, T x ∂μ)/t + ((∫ x, Q x ∂μ)+1)/q +
      k/N * (((∫ x, Q x ∂μ)+1)/(1-l^2) + S) := by
  let I := fun i j => (P i j).indicator (1 : Ω → ℝ)
  have ih (i j) : Integrable (I i j) μ := (integrable_const _).indicator (hm i j)
  have good (i j x) : I i j x ≤ pay i j x + C i x / N := by
    by_cases h : x ∈ P i j
    · simp only [I,Set.indicator_of_mem h,Pi.one_apply]
      rcases le_total (C i x) N with hu|hu
      · exact le_add_of_le_of_nonneg (hgate i j x h hu) (div_nonneg (hc i x) hN.le)
      · exact le_add_of_nonneg_of_le (hb i j x) ((one_le_div hN).mpr hu)
    · simp only [I,Set.indicator,h,if_false]
      exact add_nonneg (hb i j x) (div_nonneg (hc i x) hN.le)
  have weight (x : Ω) : (∑ i, ∑ j, I i j x) ≤ T x/t + (Q x+1)/q +
      k/N * ((Q x+1)/(1-l^2) + S) := by
    have hh := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => good i j x))
    simp only [sum_add_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum, ← sum_div] at hh
    rw [← mul_div_assoc, mul_comm (k:ℝ), mul_div_assoc, mul_comm] at hh
    have he := mul_le_mul_of_nonneg_left (hwt x) (div_nonneg (Nat.cast_nonneg k) hN.le)
    linarith only [hh,he,hdisj x]
  have hi (i) : Integrable (fun x => ∑ j, I i j x) μ :=
    integrable_finset_sum _ (fun j _ => ih i j)
  have ha : Integrable (fun x => ∑ i, ∑ j, I i j x) μ :=
    integrable_finset_sum _ (fun i _ => hi i)
  have hu : Integrable (fun x => Q x + 1) μ := hQ.add (integrable_const 1)
  have hv : Integrable (fun x => (Q x+1)/(1-l^2) + S) μ :=
    (hu.div_const _).add (integrable_const _)
  have ha' : Integrable (fun x => T x/t + (Q x+1)/q) μ := (hT.div_const _).add (hu.div_const _)
  have hz : Integrable (fun x => k/N * ((Q x+1)/(1-l^2) + S)) μ := hv.const_mul _
  have bound := integral_mono ha (show Integrable (fun x => T x/t+(Q x+1)/q+
    k/N*((Q x+1)/(1-l^2)+S)) μ from ha'.add hz) weight
  rw [integral_finset_sum _ (fun i _ => hi i), integral_add ha' hz, integral_const_mul,
    integral_add (hT.div_const _) (hu.div_const _),integral_add (hu.div_const _) (integrable_const _),
    integral_div,integral_div,integral_div,integral_add hQ (integrable_const _),
    integral_const,integral_const] at bound
  simp only [show μ.real Set.univ = 1 by simp [Measure.real],one_smul] at bound
  apply le_trans _ bound
  have he (i : Fin S) : (∑ _ : Fin k, (1/10:ℝ)) ≤ ∫ x, ∑ j, I i j x ∂μ := by
    rw [integral_finset_sum _ (fun j _ => ih i j)]
    apply sum_le_sum
    intro j _
    rw [show (∫ x, I i j x ∂μ) = μ.real (P i j) from integral_indicator_one (hm i j)]
    exact hP i j
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith only [hh]

theorem budgeted {S k T Q q t N l : ℝ} (ht : 0 < t)
    (h : 1/10*S*k ≤ T/t + (Q+1)/q + k/N*((Q+1)/(1-l^2)+S))
    (hsmall : (Q+1)/q + k/N*((Q+1)/(1-l^2)+S) ≤ 1/20*S*k) :
    S*k*t/20 ≤ T := by
  have hh : S*k/20 ≤ T/t := by linarith
  linarith only [(le_div_iff₀ ht).mp hh]

end Feasibility.Charges
