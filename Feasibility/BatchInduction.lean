import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Batch moment induction for independent increments

Independence between the previous partial sum and the next sample
suffices. The laws need not be identical. Nonnegativity and the
one-step majorant prove integrability before Fubini is applied.
-/

noncomputable section
namespace Feasibility.Batch
open MeasureTheory ProbabilityTheory TopologicalSpace

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {σ a : ℝ} {b : ℕ}

def partialSum (Z : ℕ → Ω → X) (i : ℕ) (ω : Ω) : X :=
  ∑ j ∈ Finset.range i, Z j ω

theorem measurable_partialSum {Z : ℕ → Ω → X} (hZ : ∀ i, Measurable (Z i)) (i : ℕ) :
    Measurable (partialSum Z i) := by
  induction i with
  | zero =>
    have he : partialSum Z 0 = fun _ => 0 := by funext ω; simp [partialSum]
    rw [he]
    exact measurable_const
  | succ i ih =>
    have h : partialSum Z (i+1) = fun ω => partialSum Z i ω + Z i ω := by
      funext ω
      rw [partialSum,Finset.sum_range_succ]
      rfl
    rw [h]
    exact ih.add (hZ i)

/-- A single product-law transfer, applicable to any continuous
nonnegative test function on the state space. -/
theorem transfer {Y Z : Ω → X} (hY : Measurable Y) (hZ : Measurable Z)
    (hi : IndepFun Y Z ν) {f : X → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {k : ℝ} (hy : Integrable (fun ω => f (Y ω)) ν)
    (hz : ∀ u, Integrable (fun z => f (u+z)) (ν.map Z) ∧
      (∫ z, f (u+z) ∂(ν.map Z)) ≤ f u * k) :
    Integrable (fun ω => f (Y ω + Z ω)) ν ∧
      (∫ ω, f (Y ω + Z ω) ∂ν) ≤ (∫ ω, f (Y ω) ∂ν) * k := by
  let F : X × X → ℝ := fun x => f (x.1 + x.2)
  let W := fun ω => (Y ω,Z ω)
  have he : ν.map W = (ν.map Y).prod (ν.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp hi
  have hw : Measurable W := hY.prodMk hZ
  have hF : Continuous F := hf.comp (continuous_fst.add continuous_snd)
  have hfy : Integrable f (ν.map Y) :=
    (integrable_map_measure hf.aestronglyMeasurable hY.aemeasurable).mpr hy
  have hk := hfy.mul_const k
  have hmeas : AEStronglyMeasurable F ((ν.map Y).prod (ν.map Z)) :=
    hF.aestronglyMeasurable
  have hprod : Integrable F ((ν.map Y).prod (ν.map Z)) := by
    refine (integrable_prod_iff hmeas).mpr ⟨Filter.Eventually.of_forall (fun u => (hz u).1),?_⟩
    refine hk.mono' hmeas.norm.integral_prod_right' ?_
    apply Filter.Eventually.of_forall
    intro u
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [F, Real.norm_of_nonneg (hn _)]
    exact (hz u).2
  have hm : Integrable F (ν.map W) := he.symm ▸ hprod
  refine ⟨hm.comp_measurable hw, ?_⟩
  have hy' := integral_map hY.aemeasurable hfy.aestronglyMeasurable
  have hw' := integral_map hw.aemeasurable hm.aestronglyMeasurable
  change (∫ ω, F (W ω) ∂ν) ≤ _
  rw [← hw', he, integral_prod F hprod, ← hy', ← integral_mul_const]
  exact integral_mono hprod.integral_prod_left hk (fun u => (hz u).2)

theorem moment_induction (Z : ℕ → Ω → X) (hZ : ∀ i, Measurable (Z i))
    (hi : ∀ i < b, IndepFun (partialSum Z i) (Z i) ν)
    (hm : ∀ i < b, ∀ u : X,
      Integrable (fun z => Real.cosh (a*‖u+z‖)) (ν.map (Z i)) ∧
      (∫ z, Real.cosh (a*‖u+z‖) ∂(ν.map (Z i))) ≤ Real.cosh (a*‖u‖) * Real.exp (a^2*σ^2)) :
    Integrable (fun ω => Real.cosh (a*‖partialSum Z b ω‖)) ν ∧
    (∫ ω, Real.cosh (a*‖partialSum Z b ω‖) ∂ν) ≤ Real.exp (b*(a^2*σ^2)) := by
  induction b with
  | zero =>
    simp only [partialSum, Finset.range_zero, Finset.sum_empty, norm_zero, mul_zero,
      Real.cosh_zero, Nat.cast_zero, zero_mul, Real.exp_zero]
    exact ⟨integrable_const _, by simp⟩
  | succ j ih =>
    obtain ⟨hi',hb⟩ := ih (fun i h => hi i (Nat.lt_succ_of_lt h))
      (fun i h => hm i (Nat.lt_succ_of_lt h))
    let f : X → ℝ := fun x => Real.cosh (a*‖x‖)
    have hf : Continuous f := Real.continuous_cosh.comp (continuous_const.mul continuous_norm)
    have H := transfer (measurable_partialSum hZ j) (hZ j) (hi j (Nat.lt_succ_self j))
      hf (fun _ => (Real.cosh_pos _).le) hi' (hm j (Nat.lt_succ_self j))
    have hj : partialSum Z (j+1) = fun ω => partialSum Z j ω + Z j ω := by
      funext ω
      rw [partialSum,Finset.sum_range_succ]
      rfl
    rw [hj,Nat.cast_succ,add_mul,one_mul,Real.exp_add]
    exact ⟨H.1,H.2.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)⟩

/-- A mutually independent sequence automatically has the partial-sum
independence used in the induction. -/
theorem moment_independent (Z : ℕ → Ω → X) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z ν)
    (hm : ∀ i < b, ∀ u : X,
      Integrable (fun z => Real.cosh (a*‖u+z‖)) (ν.map (Z i)) ∧
      (∫ z, Real.cosh (a*‖u+z‖) ∂(ν.map (Z i))) ≤ Real.cosh (a*‖u‖) * Real.exp (a^2*σ^2)) :
    Integrable (fun ω => Real.cosh (a*‖partialSum Z b ω‖)) ν ∧
    (∫ ω, Real.cosh (a*‖partialSum Z b ω‖) ∂ν) ≤ Real.exp (b*(a^2*σ^2)) := by
  refine moment_induction Z hZ (fun i _ => ?_) hm
  have he : partialSum Z i = ∑ j ∈ Finset.range i, Z j := by
    funext ω
    rw [partialSum, Finset.sum_apply]
  rw [he]
  exact hi.indepFun_sum_range_succ hZ i

end Feasibility.Batch
