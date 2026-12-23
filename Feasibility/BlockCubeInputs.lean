import Feasibility.BlockCubeScale
import Feasibility.BlockCubeNoise
import Feasibility.PrecisionRegimes

/-!
# A deterministic reduction with specified laws and scales

The scale of the sample perturbation, the path probability, the
column separation and the grid resolution all use the same external
precision. All density comparisons follow from uniform cubes. The
remaining data concern paths, their lifts, and projected fibers.
-/

noncomputable section
namespace Feasibility.BlockWitness.Cube
open MeasureTheory Set Real Filter

variable {d n h p c k N : ℕ} {ℓ : ℝ} {S X : Type*} [TopologicalSpace X]
  {Good : MatrixDraw d → S → Prop} {Z : ZeroFamily d (n+1) h p c}

/-- A null exceptional set in pair coordinates is harmless, even if
path sets are specified only for trials that can occur. -/
theorem path_cover (hd : 0 < d) (ℓ : ℝ) (T : Mat d)
    {labels : ℕ} {P : Fin labels → Set (NoisyDraw d)}
    {E : Set (Vec d × Vec d)} (he : (volume.prod volume) E = 0)
    (hp : ∀ ω, pair T ℓ ω ∉ E → ∃ j, ω ∈ P j) :
    noisy hd ℓ (⋃ j, P j)ᶜ = 0 := by
  refine measure_mono_null ?_ ((pair_null hd ℓ T).preimage_null he)
  intro ω hω
  by_contra hn
  exact hω (mem_iUnion.mpr (hp ω hn))

/-- Only differential-geometric, description-count and covering data
are supplied by the user of the reduction. The lifts use the same
abstract equation family across starting states. -/
structure Facts (X : Type*) [TopologicalSpace X] (ℓ : ℝ) (k : ℕ)
    (Good : MatrixDraw d → S → Prop) (N : ℕ) (Z : ZeroFamily d (n+1) h p c) where
  dim : d = 2 * (n+1)
  large : 4 ≤ n+1
  shared : 16*h ≤ d^2
  dimension : k + (n+1)^2 = d^2 + d*(n+1) + h + (n+1)
  precision : 8192*(log d + 1) ≤ ℓ
  labels : ℕ
  positiveLabels : 0 < labels
  pathCount : log labels ≤ (d:ℝ)*ℓ/128
  paths : ∀ u s, ¬ Good u s → ∃ P : Fin labels → Set (NoisyDraw d),
    noisy (d := d) (by omega) ℓ (⋃ j, P j)ᶜ = 0 ∧
      ∀ j ω, ω ∈ repeated (P j) (n+1) →
      Separated (samples noisyVector (n+1) ω) (sep ℓ) →
      Nonempty (TrialLift X Z (matrix u) (samples noisyVector (n+1) ω) (exp (-ℓ/4)))
  fiber : ℕ → Set (Point d (n+1))
  grid : ℕ → Fin N → Point d (n+1)
  approximation : ∀ U b, projectedRegular Z k U b → ∀ᶠ j in atTop,
    ∃ z ∈ fiber j, Close (exp (-ℓ/8)) (point U b) z
  cover : ∀ j z, z ∈ fiber j → (∀ i, |z i| ≤ 2) →
    ∃ t, Close (exp (-ℓ/8)) z (grid j t)
  descriptions : ℕ
  degreeFactor : ℕ
  numVars : ℕ
  descPos : 0 < descriptions
  degreePos : 0 < degreeFactor
  complexity : log descriptions + (numVars:ℝ)*log (3*(degreeFactor:ℝ)) ≤ (d:ℝ)^2*ℓ/1024
  cells : N ≤ descriptions*(3*degreeFactor)^numVars*(meshCount ℓ)^k

theorem Facts.pos (F : Facts X ℓ k Good N Z) : 0 < d := by
  have := F.dim
  omega

theorem dimension_le (hd : d = 2*(n+1)) (hs : 16*h ≤ d^2)
    (he : k + (n+1)^2 = d^2 + d*(n+1) + h + (n+1)) :
    k ≤ 2*d^2 := by
  subst d
  nlinarith

theorem count (labels : ℕ) (hp : 0 < labels) (h : log labels ≤ (d:ℝ)*ℓ/128) :
    labels * massFloor d ℓ ≤ 1 := by
  have he := (log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mp h
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [← exp_add, show (d:ℝ)*ℓ/128 + -(d:ℝ)*ℓ/128 = 0 by ring, exp_zero]

def Facts.toInputs (F : Facts X ℓ k Good N Z) :
    Inputs X (matrixLaw F.pos) (noisy F.pos ℓ) matrix noisyVector Good N Z where
  ℓ := ℓ
  t := sep ℓ
  R := √(d:ℝ)
  K := 1
  jointK := (2*(d:ℝ)^2)^(d^2)
  p₀ := massFloor d ℓ
  k := k
  labels := F.labels
  dim := F.dim
  large := F.large
  shared := F.shared
  dimension := F.dimension
  scale := exp_pos _
  scaleUpper := sep_le F.pos F.precision
  precision := by linarith [Cube.precision F.pos F.precision]
  precisionLarge := Cube.large F.pos F.precision
  small := small_mesh F.pos F.precision
  logScale := log_sep F.dim F.precision
  positiveLabels := F.positiveLabels
  pathCount := count _ F.positiveLabels F.pathCount
  pathScale := le_rfl
  continuous := noisy_continuous
  radius := noisy_radius
  nonneg := zero_le_one
  density := noisy_rotated F.pos ℓ
  tube := tube F.dim F.precision
  paths := F.paths
  unit := noisy_unit F.pos
  jointDensity := noisy_joint F.pos ℓ _
  fiber := F.fiber
  grid := F.grid
  approximation := F.approximation
  cover := F.cover
  gridCount := gridCount F.pos F.precision F.descPos F.degreePos F.complexity
    (by have := F.dim; omega) (dimension_le F.dim F.shared F.dimension) F.cells

theorem Facts.uniform (F : Facts X ℓ k Good N Z) : ∃ u, ∀ s, Good u s :=
  all_states F.toInputs.toEstimates

end Feasibility.BlockWitness.Cube
