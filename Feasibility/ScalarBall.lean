import Feasibility.ScalarTrace
import Feasibility.BallBox

/-! # Fixed halfspace oracles in the scalar model
If a test fails, give its full halfspace. Otherwise give exact membership
or the radial support of the actual ball. No answers are chosen adaptively.
-/
noncomputable section
namespace Feasibility.ScalarTrace
open FixedReplay Edges MeasureTheory Separation
open scoped RealInnerProductSpace
variable {I X : Type*} [LinearOrder I] [Fintype I] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (T : Tests I X)

def cut (w : World I) (j : I) : Cut X := ⟨-T.a w j,-T.d w j⟩
def partialTable (w : World I) (x : X) := (T.charge w x).map (cut T w)

theorem compatible (w : World I) {z : X} {r : ℝ}
    (hb : ∀ x, ‖x-z‖ ≤ r → x ∈ T.region w) :
    Compatible (partialTable T w) {z} r := by
  intro x a ha
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp ha
  have hh := (T.mem_bad w x j).mp (Tests.first_iff.mp hj).1
  constructor
  · simpa only [Reject,cut,inner_neg_left,neg_lt_neg_iff] using hh
  · rintro u (hu : u = z) y hy
    subst u
    simpa only [cut,inner_neg_left,neg_le_neg_iff] using (hb y hy j)

theorem shared_cut (w : World I) (i : I) (x : X) (h : i ∈ T.bad w x)
    (hc : T.charge w x ≠ some i) :
    ∃ c, partialTable T w x = some c ∧ partialTable T (toggle i w) x = some c := by
  let j := (T.bad w x).min' ⟨i,h⟩
  have hj : T.charge w x = some j := dif_pos (show (T.bad w x).Nonempty from ⟨i,h⟩)
  have he := Tests.first_iff.mp hj
  have hji : j < i := lt_of_le_of_ne (he.2 i h) (by intro eq; exact hc (hj.trans (congrArg some eq)))
  have eq (k : I) (hk : k < i) : k ∈ T.bad w x ↔ k ∈ T.bad (toggle i w) x := by
    rw [T.mem_bad, T.mem_bad, (T.past w i k hk).1, (T.past w i k hk).2]
  have hj' : T.charge (toggle i w) x = some j := by
    apply Tests.first_iff.mpr
    refine ⟨(eq _ hji).mp he.1, fun k hk => ?_⟩
    by_cases hi : k < i
    · exact he.2 k ((eq _ hi).mpr hk)
    · exact hji.le.trans (le_of_not_gt hi)
  refine ⟨cut T w j,by simp [partialTable,hj],?_⟩
  rw [partialTable,hj']
  simp [cut,(T.past w i j hji).1,(T.past w i j hji).2]

theorem whole (c : World I → X) (r : ℝ) :
    Charging (fun w => oracle (complete (partialTable T w) (c w) r))
      (fun w x => T.charge w x.1) := by
  constructor
  intro w i x h h'
  have hu : ∃ a, partialTable T w x.1 = some a ∧
                   partialTable T (toggle i w) x.1 = some a := by
    by_cases hi : i ∈ T.bad w x.1
    · exact shared_cut T w i x.1 hi h
    have hi' := T.incompatible w i x.1 (le_of_not_gt (mt (T.mem_bad w x.1 i).mpr hi))
    obtain ⟨a,ha,hb⟩ := shared_cut T (toggle i w) i x.1 ((T.mem_bad _ _ _).mpr hi') h'
    rw [twice] at hb
    exact ⟨a,hb,ha⟩
  obtain ⟨a,ha,hb⟩ := hu
  exact ⟨encode a, by simp [oracle,complete,ha],by simp [oracle,complete,hb]⟩

theorem accept_of_valid {O : Table X} {z y : X} {r : ℝ}
    (hv : FixedReplay.Valid O z r) (hy : ‖y-z‖ ≤ r) : O y = none := by
  specialize hv y
  cases h : O y with
  | none => rfl
  | some a =>
    rw [h] at hv
    exact False.elim (not_lt_of_ge (hv.2 y hy) hv.1)

variable {S Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {step : Ω → S → Action X S} {start : Ω → S} {allowed : X → Prop} {n : ℕ} {r W : ℝ}

/-- A common expected work budget on every input. Successful tapes are
required to exhibit an actual execution ending in a point of the ball.
Allow zero payment for failures. The count W is in units T + n Q. -/
def Budget (μ : Measure Ω) (step : Ω → S → Action X S) (start : Ω → S)
    (allowed : X → Prop) (n : ℕ) (r W : ℝ) :=
  ∀ z, allowed z → ∀ O, FixedReplay.Valid O z r → ∃ (A : Set Ω) (B : Ω → ℝ),
    MeasurableSet A ∧ Integrable B μ ∧ 2/3 ≤ μ.real A ∧ (∫ ω, B ω ∂μ) ≤ W ∧
    ∀ᵐ ω ∂μ, 0 ≤ B ω ∧ (ω ∈ A → ∃ (k : ℕ) (y : X),
      step ω (run (step ω) O (start ω) k).1 = .output y ∧ ‖y-z‖ ≤ r ∧
      (charge n (run (step ω) O (start ω) k) : ℝ) ≤ B ω)

omit [IsProbabilityMeasure μ] in
theorem hit_budget (hn : 0 < n) (h : Budget μ step start allowed n r W)
    {z : X} (hz : allowed z) {O : Table X} (hv : FixedReplay.Valid O z r) :
    ∃ (A : Set Ω) (N : Ω → ℕ), MeasurableSet A ∧
      Integrable (fun ω => (N ω : ℝ)) μ ∧ 2/3 ≤ μ.real A ∧
      (∫ ω, (N ω : ℝ) ∂μ) ≤ W/n ∧
      ∀ᵐ ω ∂μ, ω ∈ A → hit (oracle O) (policy (step ω) (start ω)) [] (N ω + 1) := by
  obtain ⟨A,B,hA,hB,hs,hb,hr⟩ := h z hz O hv
  let N := fun ω => ⌊B ω/n⌋₊
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : ∀ᵐ ω ∂μ, (N ω:ℝ) ≤ B ω/n := by
    filter_upwards [hr] with ω ho
    exact Nat.floor_le (div_nonneg ho.1 hn'.le)
  have hi : Integrable (fun ω => (N ω:ℝ)) μ := by
    apply (hB.div_const n).mono' _ _
    · have hme : Measurable (fun x : ℝ => (⌊x⌋₊ : ℝ)) := by
        apply Monotone.measurable
        intro x y hxy
        exact Nat.cast_le.mpr (Nat.floor_mono hxy)
      exact (hme.comp_aemeasurable (hB.div_const n).aemeasurable).aestronglyMeasurable
    · filter_upwards [he] with ω ho
      rwa [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  refine ⟨A,N,hA,hi,hs,?_,?_⟩
  · refine (integral_mono_ae hi (hB.div_const n) he).trans ?_
    rw [integral_div]
    exact div_le_div_of_nonneg_right hb hn'.le
  filter_upwards [hr] with ω ho
  intro ha
  obtain ⟨k,y,hy,hy',hc⟩ := ho.2 ha
  let m := (run (step ω) O (start ω) k).2.2
  have hm : m ≤ N ω := by
    apply Nat.le_floor
    rw [le_div_iff₀ hn',mul_comm,← Nat.cast_mul]
    exact le_trans (Nat.cast_le.mpr (Nat.le_add_left _ _)) hc
  have hh := hit_of_output (start ω) k y hy (accept_of_valid hv hy')
  exact hit_mono _ _ _ (Nat.succ_le_succ hm) hh

theorem count (c : World I → X) (hn : 0 < n) (hr : 0 < r)
    (hc : ∀ w, allowed (c w)) (hb : ∀ w x, ‖x-c w‖ ≤ r → x ∈ T.region w)
    (hp : Budget μ step start allowed n r W) :
    (Fintype.card I : ℝ) ≤ 6*(1+W/n) := by
  choose A N hA hN hs hq hu using fun w : World I =>
    hit_budget hn hp (hc w) (complete_valid hr.le (compatible T w (hb w)) (Set.mem_singleton _))
  exact randomized (whole T c r) (fun ω => policy (step ω) (start ω)) A N (W/n) hA hN hs hq hu

end Feasibility.ScalarTrace
