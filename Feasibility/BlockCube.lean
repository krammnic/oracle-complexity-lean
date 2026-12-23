import Feasibility.SurvivorGraph

/-!
# Uniform cubes for the matrix and trial vector

We sample the entries of the transposed matrix in a cube of radius
1/(4 d²). The smaller radius simplifies the density expression. The
continuous coordinate clamps change nothing on the two supports and
make all entry bounds hold on the entire sample spaces.
-/
noncomputable section
namespace Feasibility.BlockWitness.Cube
open MeasureTheory Set Real
open scoped ENNReal

variable {ι : Type} [Fintype ι] {s : ℝ} {d r : ℕ}

def support (ι : Type) (s : ℝ) := Icc (fun _ : ι => -s) (fun _ : ι => s)

def law (ι : Type) [Fintype ι] (s : ℝ) : Measure (ι → ℝ) :=
  (volume (support ι s))⁻¹ • volume.restrict (support ι s)

theorem mass (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    volume.real (support ι s) = (2*s)^(Fintype.card ι) := by
  have h : (fun _ : ι => -s) ≤ fun _ => s := fun _ => neg_le_self hs
  rw [support, measureReal_def, Real.volume_Icc_pi_toReal h]
  simp [sub_neg_eq_add, two_mul]

theorem probability (ι : Type) [Fintype ι] (hs : 0 < s) :
    IsProbabilityMeasure (law ι s) := by
  have hp : (volume (support ι s)).toReal ≠ 0 := by
    rw [← measureReal_def, mass ι hs.le]
    positivity
  rw [Ne, ENNReal.toReal_eq_zero_iff, not_or] at hp
  constructor
  rw [law, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hp.1 hp.2

def cap (s x : ℝ) := max (-s) (min x s)
def clip (s : ℝ) (x : ι → ℝ) (i : ι) := cap s (x i)

theorem cap_le (hs : 0 ≤ s) (x : ℝ) : |cap s x| ≤ s :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hs) (min_le_right _ _)⟩

omit [Fintype ι] in
theorem clip_eq {x : ι → ℝ} (h : x ∈ support ι s) : clip s x = x := by
  funext i
  exact (congrArg (max (-s)) (min_eq_left (h.2 i))).trans (max_eq_right (h.1 i))

theorem continuous_clip (ι : Type) [Fintype ι] (s : ℝ) :
    Continuous (clip (ι := ι) s) := by
  exact continuous_pi fun i => continuous_const.max ((continuous_apply i).min continuous_const)

def box (z a : ι → ℝ) := {x : ι → ℝ | ∀ i, |x i - z i| ≤ a i}

omit [Fintype ι] in
theorem box_eq (z a : ι → ℝ) :
    box z a = Icc (fun i => z i - a i) (fun i => z i + a i) := by
  ext x
  change (∀ i, |x i - z i| ≤ a i) ↔ (∀ i, z i - a i ≤ x i) ∧ (∀ i, x i ≤ z i + a i)
  rw [← forall_and]
  exact forall_congr' fun i => by rw [abs_le]; constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

/-- A volume-preserving change of coordinates may be applied after sampling. -/
theorem rotated_box {κ : Type} [Fintype κ] (hs : 0 < s)
    {F : (ι → ℝ) → κ → ℝ} (hf : MeasurePreserving F volume volume) :
    BoxDensity (law ι s) (F ∘ clip s) ((2*s)^Fintype.card ι)⁻¹ := by
  intro z a _
  have hb : MeasurableSet (box z a) := by rw [box_eq]; exact measurableSet_Icc
  have hfin : volume (box z a) ≠ ⊤ := by rw [box_eq]; exact isCompact_Icc.measure_ne_top
  have sub : ((F ∘ clip s) ⁻¹' box z a) ∩ support ι s ⊆ F ⁻¹' box z a := by
    intro x hx
    have h : F (clip s x) ∈ box z a := hx.1
    rwa [clip_eq hx.2] at h
  change (law ι s).real ((F ∘ clip s) ⁻¹' box z a) ≤ _ * volume.real (box z a)
  rw [law, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, mass ι hs.le,
    Measure.restrict_apply ((hf.measurable.comp (continuous_clip ι s).measurable) hb)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ENNReal.toReal_mono hfin ((measure_mono sub).trans_eq (hf.measure_preimage hb.nullMeasurableSet))

theorem density (ι : Type) [Fintype ι] (hs : 0 < s) :
    BoxDensity (law ι s) (clip s) ((2*s)^Fintype.card ι)⁻¹ :=
  rotated_box (ι := ι) (κ := ι) (F := id) hs (MeasurePreserving.id (volume : Measure (ι → ℝ)))

abbrev MatrixDraw (d : ℕ) := Fin d × Fin d → ℝ
abbrev TrialDraw (d : ℕ) := Fin d → ℝ

def width (d : ℕ) := 1 / (4*(d:ℝ)^2)
def matrixLaw {d : ℕ} (_hd : 0 < d) : Measure (MatrixDraw d) := law _ (width d)
def trial (d : ℕ) : Measure (TrialDraw d) := law _ 1

theorem width_pos (hd : 0 < d) : 0 < width d := by unfold width; positivity

instance matrix_probability (hd : 0 < d) : IsProbabilityMeasure (matrixLaw hd) :=
  probability _ (width_pos hd)

instance trial_probability (d : ℕ) : IsProbabilityMeasure (trial d) :=
  probability _ one_pos

def matrix (u : MatrixDraw d) : Mat d :=
  Matrix.toEuclideanLin (Matrix.of fun i j => clip (width d) u (j,i))

def vector (ω : TrialDraw d) : Vec d :=
  (WithLp.equiv 2 _).symm (clip 1 ω)

theorem continuous_vector {d : ℕ} : Continuous (vector (d := d)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp
    (continuous_clip _ _)

theorem entry (u : MatrixDraw d) (i j : Fin d) :
    matrix u (EuclideanSpace.single i 1) j = clip (width d) u (i,j) := by
  simp [matrix, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.single_apply]

theorem small (hd : 0 < d) (u : MatrixDraw d) : Survivors.SmallMatrix (matrix u) := by
  intro i j
  rw [entry]
  refine (cap_le (width_pos hd).le _).trans ?_
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem radius (ω : TrialDraw d) : ‖vector ω‖ ≤ √(d:ℝ) := by
  apply le_sqrt_of_sq_le
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin d, (1:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact cap_le zero_le_one _) _
    _ = d := by simp

theorem unit (hd : 0 < d) (u : MatrixDraw d) (ω : Fin r → TrialDraw d) :
    ∀ i, |point (matrix u) (samples vector r ω) i| ≤ 1 := by
  rintro (⟨i,j⟩|⟨i,j⟩)
  · apply (small hd u i j).trans
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact (one_div_le_one_div_of_le zero_lt_one hd').trans_eq (div_one _)
  · exact cap_le zero_le_one _

end Feasibility.BlockWitness.Cube
