import Feasibility.BlockWitness
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# From regular fibers to one map for every starting state (Appendix E)

Quantitative inputs are made explicit in `Estimates`. They include the
fiber approximation, the grid size and the small-ball estimates. The
finite union over grid cells, passage to the limiting event, combination
of trial witnesses and averaging over the first factor are proved here.
No measurability or countability assumption on the set of states is used.
-/

noncomputable section
namespace Feasibility.BlockWitness
open MeasureTheory Set Filter
open scoped ENNReal

variable {d r N : ℕ}
variable {M Ω S : Type*} [MeasurableSpace M] [MeasurableSpace Ω]
variable {μ : Measure M} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The projected coordinates (U,B), in dimension d² + dr. -/
abbrev Point (d r : ℕ) := (Fin d × Fin d ⊕ Fin r × Fin d) → ℝ

def point (T : Mat d) (b : Fin r → Vec d) : Point d r :=
  Sum.elim (fun ij => T (EuclideanSpace.single ij.1 1) ij.2) (fun ij => b ij.1 ij.2)

def Close (a : ℝ) (x y : Point d r) := ∀ i, |x i - y i| ≤ a

theorem Close.trans {a c : ℝ} {x y z : Point d r} (h₁ : Close a x y)
    (h₂ : Close c y z) : Close (a + c) x z := by
  intro i
  exact (abs_sub_le _ (y i) _).trans (add_le_add (h₁ i) (h₂ i))

theorem close_of_frobenius {T U : Mat d} (b : Fin r → Vec d)
    {ρ : ℝ} (h : frobenius (U - T) ≤ ρ) : Close ρ (point T b) (point U b) := by
  rintro (⟨i, j⟩ | ⟨i, j⟩)
  · have he := (PiLp.norm_apply_le (columns d (U - T) i) j).trans
      ((PiLp.norm_apply_le (columns d (U - T)) i).trans h)
    rw [Real.norm_eq_abs] at he
    rw [abs_sub_comm]
    exact he
  · have hn : 0 ≤ ρ := (norm_nonneg _).trans h
    simpa [point] using hn

/-- A finite union bound with a common upper bound on cell mass. -/
theorem grid_mass {X : Type*} [MeasurableSpace X] {ξ : Measure X}
    [IsFiniteMeasure ξ] (A : Fin N → Set X) {v : ℝ} (h : ∀ i, ξ.real (A i) ≤ v) :
    ξ.real (⋃ i, A i) ≤ N * v := by
  refine (measureReal_iUnion_fintype_le A).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp)

/-- A set covered eventually (with a different threshold at each point)
by sets of mass at most C has mass at most C. Only continuity from below
is needed. The regular locus need not itself be proved measurable. -/
theorem eventual_mass {X : Type*} [MeasurableSpace X] {ξ : Measure X}
    [IsFiniteMeasure ξ] {E : Set X} (A : ℕ → Set X) {C : ℝ}
    (hA : ∀ n, ξ.real (A n) ≤ C) (hE : ∀ x ∈ E, ∀ᶠ n in atTop, x ∈ A n) :
    ξ.real E ≤ C := by
  let B : ℕ → Set X := fun n => {x | ∀ k ≥ n, x ∈ A k}
  have hB : Monotone B := fun _ _ h x hx k hk => hx k (h.trans hk)
  have hsub : E ⊆ ⋃ n, B n := by
    intro x hx
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hE x hx)
    exact mem_iUnion.2 ⟨n, hn⟩
  have hn : 0 ≤ C := measureReal_nonneg.trans (hA 0)
  refine ENNReal.toReal_le_of_le_ofReal hn ((measure_mono hsub).trans ?_)
  rw [hB.measure_iUnion]
  refine iSup_le fun n => ?_
  have hs : B n ⊆ A n := fun _ hx => hx n le_rfl
  exact (measure_mono hs).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ξ _) hn).2 (hA n))

/-- Averaging, even for a set E only controlled in outer measure. -/
theorem small_section {E : Set (M × Ω)} {c : ℝ}
    (h : (μ.prod ν).real E < c) : ∃ m, ν.real (Prod.mk m ⁻¹' E) < c := by
  classical
  let F := toMeasurable (μ.prod ν) E
  have hF : (μ.prod ν) F < ENNReal.ofReal c := by
    rw [show (μ.prod ν) F = (μ.prod ν) E from measure_toMeasurable _]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 h
  by_contra! hbad
  apply (not_le_of_gt hF)
  rw [Measure.prod_apply (measurableSet_toMeasurable _ _)]
  calc
    _ = ∫⁻ _ : M, ENNReal.ofReal c ∂μ := by simp
    _ ≤ _ := by
      apply lintegral_mono
      intro m
      exact ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).2 (hbad m)).trans
        (measure_mono (preimage_mono (subset_toMeasurable _ _)))

/-- The event that the ith column is too close to the others. -/
def bad (b : Ω → Fin r → Vec d) (t : ℝ) (i : Fin r) : Set Ω :=
  {ω | ∃ y ∈ others (b ω) i, ‖b ω i - y‖ < t}

/-- Given a pattern P, losing at most a 1/(2r) fraction per column
leaves at least half the mass. This uses the actual mass of P. -/
theorem separated_mass {b : Ω → Fin r → Vec d} {P E : Set Ω} {t : ℝ}
    (hbad : ∀ i, 2 * r * ν.real (P ∩ bad b t i) ≤ ν.real P)
    (hgood : ∀ ω ∈ P, Separated (b ω) t → ω ∈ E) :
    ν.real P / 2 ≤ ν.real E := by
  let A (i : Fin r) := P ∩ bad b t i
  have sub : P ⊆ E ∪ ⋃ i, A i := by
    intro ω hω
    by_cases he : Separated (b ω) t
    · exact Or.inl (hgood ω hω he)
    · unfold Separated at he
      push_neg at he
      obtain ⟨i, y, hy, hlt⟩ := he
      exact Or.inr (mem_iUnion.2 ⟨i, hω, y, hy, hlt⟩)
  have hu := (measureReal_mono (μ := ν) sub).trans (measureReal_union_le _ _)
  have hb : ν.real (⋃ i, A i) ≤ ν.real P / 2 := by
    by_cases hr : r = 0
    · subst r
      simp; exact div_nonneg measureReal_nonneg (by norm_num)
    have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have hp : 0 < 2 * (r : ℝ) := by linarith
    calc
      _ ≤ r * (ν.real P / (2 * r)) := grid_mass A fun i =>
        (le_div_iff₀' hp).2 (hbad i)
      _ = ν.real P / 2 := by field_simp; ring
  linarith

/-- Inputs to the probability comparison. N is the number of cells
after taking the finite union over all abstract descriptions. The
pattern and witnesses may depend on the starting state, while the
regular locus, approximating fibers and grid are common to all states.
The estimates are premises, not consequences of a machine model here. -/
structure Estimates (μ : Measure M) (ν : Measure Ω)
    (T : M → Mat d) (b : Ω → Fin r → Vec d) (Good : M → S → Prop) (N : ℕ) where
  p : ℝ
  t : ℝ
  δ : ℝ
  ρ : ℝ
  v : ℝ
  t_pos : 0 < t
  rho_small : ρ ≤ 1 / 4
  scale : 2 * r * δ / t ≤ ρ
  gap : N * v < p ^ r / 2
  unit : ∀ m ω i, |point (T m) (b ω) i| ≤ 1
  regular : Mat d → (Fin r → Vec d) → Prop
  fiber : ℕ → Set (Point d r)
  grid : ℕ → Fin N → Point d r
  approx : ∀ U B, regular U B → ∀ᶠ n in atTop,
    ∃ z ∈ fiber n, Close ρ (point U B) z
  hit : ∀ n z, z ∈ fiber n → (∀ i, |z i| ≤ 2) → ∃ j, Close ρ z (grid n j)
  cell : ∀ n j, (μ.prod ν).real
    {x | Close (3 * ρ) (point (T x.1) (b x.2)) (grid n j)} ≤ v
  trial : ∀ m s, ¬ Good m s → ∃ P : Set Ω,
    p ^ r ≤ ν.real P ∧
    (∀ i, 2 * r * ν.real (P ∩ bad b t i) ≤ ν.real P) ∧
    ∀ ω ∈ P, Separated (b ω) t → ∃ w : Fin r → Vec d,
      (∀ i, ‖w i + T m (b ω i)‖ ≤ 2 * δ) ∧
      ∀ U : Mat d, (∀ i, U (b ω i) = -w i) → regular U (b ω)

variable {T : M → Mat d} {b : Ω → Fin r → Vec d} {Good : M → S → Prop}

/-- Uniformity over all starting states, including arbitrary real advice.
The passage to the limit and averaging are done *before* choosing a state. -/
theorem all_states (h : Estimates μ ν T b Good N) : ∃ m, ∀ s, Good m s := by
  let E : Set (M × Ω) := {x | ∃ U : Mat d,
    h.regular U (b x.2) ∧ frobenius (U - T x.1) ≤ h.ρ}
  let C (n : ℕ) (j : Fin N) : Set (M × Ω) :=
    {x | Close (3 * h.ρ) (point (T x.1) (b x.2)) (h.grid n j)}
  have hex : (μ.prod ν).real E ≤ N * h.v := by
    apply eventual_mass (fun n => ⋃ j, C n j) (fun n => grid_mass (C n) (h.cell n))
    rintro ⟨m, ω⟩ ⟨U, hu, hnear⟩
    filter_upwards [h.approx U (b ω) hu] with n hn
    obtain ⟨z, hz, hz'⟩ := hn
    have hclose := (close_of_frobenius (b ω) hnear).trans hz'
    have hbox (i) : |z i| ≤ 2 := by
      have hi := hclose i
      have htri := abs_sub_abs_le_abs_sub (z i) (point (T m) (b ω) i)
      rw [abs_sub_comm] at htri
      linarith [h.unit m ω i, h.rho_small]
    obtain ⟨j, hj⟩ := h.hit n z hz hbox
    refine mem_iUnion.2 ⟨j, ?_⟩
    change Close (3 * h.ρ) _ _
    rw [show 3 * h.ρ = h.ρ + h.ρ + h.ρ by ring]
    exact hclose.trans hj
  obtain ⟨m, hm⟩ := small_section (hex.trans_lt h.gap)
  refine ⟨m, fun s => ?_⟩
  by_contra hs
  obtain ⟨P, hP, hbad, hw⟩ := h.trial m s hs
  apply (not_le_of_gt hm)
  refine (div_le_div_of_nonneg_right hP (by norm_num : (0 : ℝ) ≤ 2)).trans
    (separated_mass hbad ?_)
  intro ω hω hsep
  obtain ⟨w, hres, hreg⟩ := hw ω hω hsep
  obtain ⟨U, hU, hnorm⟩ := near (T m) h.t_pos hsep hres
  exact ⟨U, hreg U hU, hnorm.trans h.scale⟩

end Feasibility.BlockWitness
