import Feasibility.BlockSampling

/-!
# One common pattern in independent trials

Split off any one trial from the restricted product measure. Its
distance from the span of the other columns admits the small-ball
bound without conditioning on a null fiber.
-/

noncomputable section
namespace Feasibility.BlockWitness
open Set MeasureTheory Module
open scoped ENNReal

variable {d r n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {ν : Measure Ω} [IsProbabilityMeasure ν]

abbrev iid (ν : Measure Ω) (r : ℕ) := Measure.pi (fun _ : Fin r => ν)
def repeated (P : Set Ω) (r : ℕ) := univ.pi (fun _ : Fin r => P)
def samples (b : Ω → Vec d) (r : ℕ) (x : Fin r → Ω) (i : Fin r) := b (x i)

theorem repeated_mass (P : Set Ω) (r : ℕ) :
    (iid ν r).real (repeated P r) = ν.real P ^ r := by
  unfold iid repeated
  rw [measureReal_def, Measure.pi_pi]
  simp [Measure.real]

/-- A section bound of C costs at most C times the mass of the
remaining n independent trials on the chosen pattern P. -/
theorem section_bound {A : Set (Fin (n+1) → Ω)} (P : Set Ω) (i : Fin (n+1))
    (hA : MeasurableSet A) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ x : Fin n → Ω, ν.real {ω | i.insertNth (α := fun _ => Ω) ω x ∈ A} ≤ C) :
    (iid ν (n+1)).real (repeated P (n+1) ∩ A) ≤ C * ν.real P ^ n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) i
  let ξ := ν.restrict P
  have hpres : MeasurePreserving e.symm (ξ.prod (iid ξ n)) (iid ξ (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ => ξ) i).symm
  have hbound : iid ξ (n+1) A ≤ ENNReal.ofReal C * (ν P) ^ n := by
    rw [← hpres.map_eq, Measure.map_apply e.symm.measurable hA,
      Measure.prod_apply_symm (e.symm.measurable hA)]
    calc
      _ ≤ ∫⁻ _ : Fin n → Ω, ENNReal.ofReal C ∂(iid ξ n) := by
        apply lintegral_mono
        intro x
        exact (Measure.restrict_apply_le P _).trans
          ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν _) hC).2 (hs x))
      _ = _ := by rw [lintegral_const]; simp [iid, ξ, Measure.pi_univ]
  unfold repeated iid
  rw [measureReal_def, inter_comm, ← Measure.restrict_apply hA, Measure.restrict_pi_pi]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (measure_ne_top ν _))) hbound
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_pow,
    measureReal_def, iid, ξ] using h

omit [MeasurableSpace Ω] in
theorem others_insert (b : Ω → Vec d) (i : Fin (n+1)) (ω : Ω) (x : Fin n → Ω) :
    others (samples b (n+1) (i.insertNth (α := fun _ => Ω) ω x)) i =
      Submodule.span ℝ (range (b ∘ x)) := by
  unfold others
  congr 1
  ext z
  constructor
  · rintro ⟨j, hj, rfl⟩
    cases j using i.succAboveCases
    · exact (hj rfl).elim
    · rename_i j
      exact ⟨j, by simp [samples]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨i.succAbove j, i.succAbove_ne j, by simp [samples]⟩

/-- Fubini and the rotated tube bound give the ith column estimate
with respect to the actual mass of the repeated pattern. -/
theorem column_bad (P : Set Ω) (b : Ω → Vec d) (i : Fin (n+1))
    {K R t : ℝ} (hn : n ≤ d) (hK : 0 ≤ K) (ht : 0 ≤ t) (htR : t ≤ R)
    (hb : ∀ ω, ‖b ω‖ ≤ R) (hdensity : RotatedDensity ν b K)
    (hA : MeasurableSet (bad (samples b (n+1)) t i))
    (hbudget : 2 * ((n+1 : ℕ) : ℝ) * (K * ((2 * R) ^ n * (2 * t) ^ (d-n))) ≤ ν.real P) :
    2 * ((n+1 : ℕ) : ℝ) * (iid ν (n+1)).real
      (repeated P (n+1) ∩ bad (samples b (n+1)) t i) ≤
      (iid ν (n+1)).real (repeated P (n+1)) := by
  let C := K * ((2 * R) ^ n * (2 * t) ^ (d-n))
  have hR := ht.trans htR
  have hC : 0 ≤ C := by unfold C; positivity
  have hsec : ∀ x : Fin n → Ω, ν.real
      {ω | i.insertNth (α := fun _ => Ω) ω x ∈ bad (samples b (n+1)) t i} ≤ C := by
    intro x
    simp only [bad, mem_setOf_eq, others_insert, samples, Fin.insertNth_apply_same]
    have hs : finrank ℝ (Submodule.span ℝ (range (b ∘ x))) ≤ n := by
      simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) (b ∘ x)
    exact subspace_tube _ b hs hn hK ht htR hb hdensity
  rw [repeated_mass, pow_succ']
  have he := mul_le_mul_of_nonneg_left (section_bound P i hA hC hsec)
    (by positivity : (0 : ℝ) ≤ 2 * ((n+1 : ℕ) : ℝ))
  rw [← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right hbudget (pow_nonneg measureReal_nonneg _))

omit [MeasurableSpace Ω] in
/-- Strict proximity is open even as the rank of the span jumps.
Take the union over all fixed vectors of coefficients. -/
theorem bad_open [TopologicalSpace Ω] (b : Ω → Vec d) (hb : Continuous b)
    (i : Fin r) (t : ℝ) : IsOpen (bad (samples b r) t i) := by
  let J := {j : Fin r | j ≠ i}
  let u (x : Fin r → Ω) := J.restrict (samples b r x)
  have hs (x) : others (samples b r x) i = Submodule.span ℝ (range (u x)) := by
    rw [show range (u x) = _ from Set.range_restrict (samples b r x) J]
    rfl
  let A (c : J → ℝ) := {x : Fin r → Ω | ‖b (x i) - ∑ j, c j • u x j‖ < t}
  have he : bad (samples b r) t i = ⋃ c, A c := by
    ext x
    simp only [bad, mem_setOf_eq, hs, Submodule.mem_span_range_iff_exists_fun,
      mem_iUnion, A]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, ht⟩
      exact ⟨c, ht⟩
    · rintro ⟨c, ht⟩
      exact ⟨_, ⟨c, rfl⟩, ht⟩
  rw [he]
  refine isOpen_iUnion fun c => isOpen_lt (Continuous.norm (Continuous.sub
    (hb.comp (continuous_apply i)) ?_)) continuous_const
  exact continuous_finset_sum _ fun j _ =>
    continuous_const.smul (hb.comp (continuous_apply j.1))

/-- Select one common pattern and establish both probabilistic inputs
of `Estimates.trial`. There are n+1 columns and at most n others. -/
theorem iid_pattern [TopologicalSpace Ω] [OpensMeasurableSpace (Fin (n+1) → Ω)]
    {N : ℕ} {P : Fin N → Set Ω} {K R t p : ℝ}
    (hN : 0 < N) (hp : 0 ≤ p) (hcount : N * p ≤ 1)
    (hcover : ν ((⋃ i, P i)ᶜ) = 0)
    (b : Ω → Vec d) (hcont : Continuous b)
    (hn : n ≤ d) (hK : 0 ≤ K) (ht : 0 ≤ t) (htR : t ≤ R)
    (hb : ∀ ω, ‖b ω‖ ≤ R) (hdensity : RotatedDensity ν b K)
    (hbudget : 2 * ((n+1 : ℕ) : ℝ) * (K * ((2 * R) ^ n * (2 * t) ^ (d-n))) ≤ p) :
    ∃ j, p ^ (n+1) ≤ (iid ν (n+1)).real (repeated (P j) (n+1)) ∧
      ∀ i, 2 * ((n+1 : ℕ) : ℝ) * (iid ν (n+1)).real
        (repeated (P j) (n+1) ∩ bad (samples b (n+1)) t i) ≤
        (iid ν (n+1)).real (repeated (P j) (n+1)) := by
  obtain ⟨j, hj⟩ := frequent_pattern hN hcount hcover
  refine ⟨j, ?_, fun i => column_bad _ b i hn hK ht htR hb hdensity
    (bad_open b hcont i t).measurableSet (hbudget.trans hj)⟩
  rw [repeated_mass]
  exact pow_le_pow_left₀ hp hj _

end Feasibility.BlockWitness
