import Feasibility.BlockProbability
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quantitative bounds for the block probability comparison

These lemmas give explicit sufficient conditions for the pattern, cell,
scale and gap bounds of `BlockWitness.Estimates`. The sign-pattern count
and density estimates themselves are inputs.
-/

noncomputable section
namespace Feasibility.BlockWitness
open Set MeasureTheory Real

variable {d r k N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- A generic path of mass at least p exists whenever the total label
count is at most 1/p. Nongeneric trials may form a null set. -/
theorem frequent_pattern {p : ℝ} {P : Fin N → Set Ω} (hN : 0 < N)
    (hcount : N * p ≤ 1) (hcover : ν ((⋃ i, P i)ᶜ) = 0) :
    ∃ i, p ≤ ν.real (P i) := by
  classical
  by_contra! h
  have hnull : ν.real ((⋃ i, P i)ᶜ) = 0 := by rw [measureReal_def, hcover, ENNReal.toReal_zero]
  have hone := measureReal_union_le (μ := ν) (⋃ i, P i) ((⋃ i, P i)ᶜ)
  rw [union_compl_self, measureReal_univ_eq_one, hnull, add_zero] at hone
  have hex : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hs : ∑ i, ν.real (P i) < ∑ _i : Fin N, p :=
    Finset.sum_lt_sum_of_nonempty hex (fun i _ => h i)
  have hlt := (hone.trans (measureReal_iUnion_fintype_le P)).trans_lt hs
  exact not_lt_of_ge hcount (by simpa using hlt)

/-- The volume of a rectangular box with unequal, nonnegative radii. -/
theorem box_volume {ι : Type*} [Fintype ι] (z a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    volume.real {x : ι → ℝ | ∀ i, |x i - z i| ≤ a i} = ∏ i, 2 * a i := by
  let lo (i : ι) := z i - a i
  let hi (i : ι) := z i + a i
  have he : {x : ι → ℝ | ∀ i, |x i - z i| ≤ a i} = Icc lo hi := by
    ext x
    change (∀ i, |x i - z i| ≤ a i) ↔ (∀ i, lo i ≤ x i) ∧ (∀ i, x i ≤ hi i)
    simp only [abs_le, lo, hi, forall_and]
    exact and_congr (forall_congr' fun _ => by constructor <;> intro h <;> linarith)
      (forall_congr' fun _ => by constructor <;> intro h <;> linarith)
  have hle : lo ≤ hi := fun i => by dsimp [lo, hi]; linarith [ha i]
  rw [he, measureReal_def, Real.volume_Icc_pi_toReal hle]
  exact Finset.prod_congr rfl fun i _ => by dsimp [lo, hi]; ring

/-- A density bound tested on bounded axis-aligned boxes. -/
def BoxDensity {ι : Type*} [Fintype ι] (ν : Measure Ω) (F : Ω → ι → ℝ) (K : ℝ) :=
  ∀ z a : ι → ℝ, (∀ i, 0 ≤ a i) →
    ν.real {ω | ∀ i, |F ω i - z i| ≤ a i} ≤
      K * volume.real {x : ι → ℝ | ∀ i, |x i - z i| ≤ a i}

omit [IsProbabilityMeasure ν] in
/-- A grid cell enlarged by 2ρ from a center at sup distance at most
ρ is covered by a box of exact volume (6ρ)^(d²+dr). -/
theorem cell_mass (F : Ω → Point d r) {K ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdensity : BoxDensity ν F K)
    (z : Point d r) :
    ν.real {ω | Close (3 * ρ) (F ω) z} ≤ K * (6 * ρ) ^ (d ^ 2 + d * r) := by
  have ha : ∀ _i : (Fin d × Fin d ⊕ Fin r × Fin d), 0 ≤ 3 * ρ := fun _ => by linarith
  have h := hdensity z (fun _ => 3 * ρ) ha
  rw [box_volume _ _ ha] at h
  simpa [Close, show 2 * (3 * ρ) = 6 * ρ by ring, sq, mul_comm r d] using h

/-- After rotating the span into the first a coordinates, the tube
around it has probability at most the density bound times the volume
of a box with a wide coordinates and c thin coordinates. In Appendix E
a = r-1, c = d-r+1 and R = √d. -/
theorem tube_mass {a c : ℕ} (F : Ω → (Fin a ⊕ Fin c) → ℝ)
    {K R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hdensity : BoxDensity ν F K)
    (P : Set Ω) (hwide : ∀ ω ∈ P, ∀ i, |F ω (.inl i)| ≤ R)
    (hthin : ∀ ω ∈ P, ∀ j, |F ω (.inr j)| ≤ t) :
    ν.real P ≤ K * ((2 * R) ^ a * (2 * t) ^ c) := by
  let s : (Fin a ⊕ Fin c) → ℝ := Sum.elim (fun _ => R) (fun _ => t)
  let A := {x : (Fin a ⊕ Fin c) → ℝ | ∀ i, |x i - (0 : ℝ)| ≤ s i}
  have hsub : P ⊆ F ⁻¹' A := by
    intro ω hω
    change ∀ i, |F ω i - 0| ≤ s i
    simp only [sub_zero]
    rintro (i | j)
    · exact hwide ω hω i
    · exact hthin ω hω j
  have hs : ∀ i, 0 ≤ s i := by rintro (i | j); exact hR; exact ht
  have hvol : volume.real A = (2 * R) ^ a * (2 * t) ^ c := by
    unfold A
    rw [box_volume (fun _ => 0) s hs, Fintype.prod_sum_type]
    simp [s]
  rw [← hvol]
  exact (measureReal_mono hsub).trans (hdensity (fun _ => 0) s hs)

/-- Exponentiating the log(2r/t) estimate gives the perturbation scale. -/
theorem scale_bound {ℓ t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h : log (2 * r / t) ≤ ℓ / 8) :
    2 * r * exp (-ℓ / 4) / t ≤ exp (-ℓ / 8) := by
  have hp : 0 < 2 * (r : ℝ) / t := by positivity
  have hz := (log_le_iff_le_exp hp).mp h
  calc
    _ = (2 * r / t) * exp (-ℓ / 4) := by ring
    _ ≤ exp (ℓ / 8) * exp (-ℓ / 4) :=
      mul_le_mul_of_nonneg_right hz (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- A numerical version of the comparison in (det:exception).
N includes the union over descriptions. K bounds the joint density.
The count pays exp(kℓ/8) for the mesh size. The remaining overhead,
including density and the factor 6 per projected coordinate, may
consume d²ℓ/256 in the exponent. -/
theorem probability_gap {K p ℓ : ℝ}
    (hd : d = 2 * r) (hℓ : 0 ≤ ℓ) (hlarge : 256 * log 2 < (d : ℝ) ^ 2 * ℓ)
    (hp : exp (-(d : ℝ) * ℓ / 128) ≤ p)
    (hcodim : 8 * k + d ^ 2 ≤ 8 * (d ^ 2 + d * r))
    (hcount : N * K * 6 ^ (d ^ 2 + d * r) ≤
      exp ((d : ℝ) ^ 2 * ℓ / 256 + k * ℓ / 8)) :
    N * (K * (6 * exp (-ℓ / 8)) ^ (d ^ 2 + d * r)) < p ^ r / 2 := by
  let D := d ^ 2 + d * r
  have hcod : 8 * (k : ℝ) + (d : ℝ) ^ 2 ≤ 8 * (D : ℝ) := by
    exact_mod_cast hcodim
  have hd' : (d : ℝ) = 2 * r := by exact_mod_cast hd
  have hsmall : (d : ℝ) ^ 2 * ℓ / 256 + k * ℓ / 8 + D * (-ℓ / 8) <
      r * (-(d : ℝ) * ℓ / 128) - log 2 := by
    have he : (d : ℝ) * d * ℓ = 2 * r * d * ℓ := congrArg (fun a : ℝ => a * d * ℓ) hd'
    linarith only [hlarge, mul_le_mul_of_nonneg_right hcod hℓ, he,
      mul_nonneg (sq_nonneg (d : ℝ)) hℓ]
  calc
    _ = N * K * 6 ^ D * exp (-ℓ / 8) ^ D := by dsimp [D]; rw [mul_pow]; ring
    _ ≤ exp ((d : ℝ) ^ 2 * ℓ / 256 + k * ℓ / 8) * exp (-ℓ / 8) ^ D :=
      mul_le_mul_of_nonneg_right hcount (pow_nonneg (exp_pos _).le _)
    _ < exp (-(d : ℝ) * ℓ / 128) ^ r / 2 := by
      rw [← exp_nat_mul, ← exp_add, ← exp_nat_mul, ← exp_log (by norm_num : (0 : ℝ) < 2),
        ← exp_sub]
      exact exp_lt_exp.mpr hsmall
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos _).le hp r) (by norm_num)

end Feasibility.BlockWitness
