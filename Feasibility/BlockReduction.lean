import Feasibility.BlockTrials
import Feasibility.BlockComponents

/-!
# Assembling the one-block reduction in Appendix E

`Inputs.toEstimates` connects the independent-trial construction,
component argument, KKT linear algebra and finite grid bounds. A
description in the polynomial family may have singular zeros. Only
the regular ones are passed to the fiber approximation hypothesis.
The remaining inputs include a construction of the lifted sheets from
a machine, critical-value nullity, and quantitative algebraic geometry.
-/

noncomputable section
namespace Feasibility.BlockWitness
open Set MeasureTheory Real Module Filter
open scoped RealInnerProductSpace

variable {d r n h p c N : ℕ}

abbrev LocalPair (p c : ℕ) := Vec p × Vec c
abbrev Differential (d r h p c : ℕ) :=
  Variables d r h (LocalPair p c) →ₗ[ℝ] Equations d r (LocalPair p c)

/-- Z U B J means that a system in the family has a zero projecting
to (U,B) with differential J. The local dimensions may be padded. -/
abbrev ZeroFamily (d r h p c : ℕ) :=
  Mat d → (Fin r → Vec d) → Differential d r h p c → Prop

def projectedRegular (Z : ZeroFamily d r h p c) (k : ℕ)
    (U : Mat d) (B : Fin r → Vec d) : Prop :=
  ∃ J, Z U B J ∧ Function.Surjective J ∧ finrank ℝ (LinearMap.ker J) = k

/-- Input at a noncritical maximum. No invertibility of the KKT
systems or surjectivity of the joint differential is assumed here. -/
structure LiftedZero (Z : ZeroFamily d r h p c) (U : Mat d) (B : Fin r → Vec d) where
  J : Differential d r h p c
  zero : Z U B J
  K : Fin r → LocalPair p c →ₗ[ℝ] LocalPair p c
  blocks : BlockForm J B K
  A : Fin r → Vec p →ₗ[ℝ] Vec c
  At : Fin r → Vec c →ₗ[ℝ] Vec p
  H : Fin r → Mat p
  kkt : ∀ i y l, K i (y, l) = (H i y + At i l, A i y)
  adj : ∀ i l y, ⟪At i l, y⟫ = ⟪l, A i y⟫
  rows : ∀ i, Function.Surjective (A i)
  nondegenerate : ∀ i y, A i y = 0 →
    (∀ v, A i v = 0 → ⟪H i y, v⟫ = 0) → y = 0

theorem LiftedZero.regular {Z : ZeroFamily d r h p c}
    {U : Mat d} {B : Fin r → Vec d} {k : ℕ} (L : LiftedZero Z U B)
    {t : ℝ} (ht : 0 < t) (hs : Separated B t)
    (hd : d = 2 * r) (hr : 4 ≤ r) (hh : 16 * h ≤ d ^ 2)
    (hk : k + r ^ 2 = d ^ 2 + d * r + h + r) :
    projectedRegular Z k U B := by
  have hK (i) : Function.Surjective (L.K i) :=
    (lagrange_bijective _ _ _ _ (L.kkt i) (L.adj i) (L.rows i) (L.nondegenerate i)).2
  exact ⟨L.J, L.zero, joint_surjective ht hs L.blocks hK,
    Nat.add_right_cancel ((codimension ht hs L.blocks hK hd hr hh).1.trans hk.symm)⟩

variable {X : Type*} [TopologicalSpace X]

/-- On a tuple following a common pattern, the tilt, branch data and
matrix-coordinate constraints must belong to the same lifted family. -/
structure TrialLift [MeasurableSpace (Vec r)] (X : Type*) [TopologicalSpace X]
    (Z : ZeroFamily d r h p c) (T : Mat d) (B : Fin r → Vec d) (δ : ℝ) where
  sheets : Fin r → Sheet X r δ
  γ : Measure (Vec r)
  positive : Measure.IsOpenPosMeasure γ
  critical : Fin r → Set (Vec r)
  null : ∀ i, γ (critical i) = 0
  a : Fin r → X → Vec d
  error : ∀ i, ‖a i (sheets i).trial + T (B i)‖ ≤ δ
  displacement : ∀ i x, x ∈ (sheets i).D →
    ‖a i x - a i (sheets i).trial‖ ≤ ‖(sheets i).u x - (sheets i).u (sheets i).trial‖
  lift : ∀ (η : Vec r) (x : Fin r → X),
    (∀ i, η ∉ critical i ∧ x i ∈ (sheets i).D ∧
      IsMaxOn ((sheets i).objective η) (sheets i).D (x i)) →
    ∀ U : Mat d, (∀ i, U (B i) = -a i (x i)) → Nonempty (LiftedZero Z U B)

theorem TrialLift.realize [MeasurableSpace (Vec r)] {Z : ZeroFamily d r h p c}
    {T : Mat d} {B : Fin r → Vec d} {δ t : ℝ} {k : ℕ}
    (L : TrialLift X Z T B δ) (hδ : 0 < δ) (ht : 0 < t) (hs : Separated B t)
    (hd : d = 2 * r) (hr : 4 ≤ r) (hh : 16 * h ≤ d ^ 2)
    (hk : k + r ^ 2 = d ^ 2 + d * r + h + r) :
    ∃ w : Fin r → Vec d, (∀ i, ‖w i + T (B i)‖ ≤ 2 * δ) ∧
      ∀ U : Mat d, (∀ i, U (B i) = -w i) → projectedRegular Z k U B := by
  letI := L.positive
  obtain ⟨η, x, hx⟩ := trial_witness L.γ L.sheets hδ L.critical L.null T B L.a
    L.error L.displacement
  refine ⟨fun i => L.a i (x i), fun i => (hx i).2, fun U hu => ?_⟩
  obtain ⟨D⟩ := L.lift η x (fun i => (hx i).1) U hu
  exact D.regular ht hs hd hr hh hk

variable {M Ω S : Type*} [MeasurableSpace M] [MeasurableSpace Ω] [TopologicalSpace Ω]

/-- Quantitative and geometric inputs before any trial selection or
averaging. The column count is n+1. The sample space Ω is for one trial.
All matrices across all states use a common family Z. -/
structure Inputs [MeasurableSpace (Vec (n+1))] (X : Type*) [TopologicalSpace X]
    (μ : Measure M) (ν : Measure Ω) (T : M → Mat d) (b : Ω → Vec d)
    (Good : M → S → Prop) (N : ℕ) (Z : ZeroFamily d (n+1) h p c) where
  ℓ : ℝ
  t : ℝ
  R : ℝ
  K : ℝ
  jointK : ℝ
  p₀ : ℝ
  k : ℕ
  labels : ℕ
  dim : d = 2 * (n+1)
  large : 4 ≤ n+1
  shared : 16 * h ≤ d ^ 2
  dimension : k + (n+1)^2 = d^2 + d*(n+1) + h + (n+1)
  scale : 0 < t
  scaleUpper : t ≤ R
  precision : 0 ≤ ℓ
  precisionLarge : 256 * log 2 < (d : ℝ)^2 * ℓ
  small : exp (-ℓ / 8) ≤ 1 / 4
  logScale : log (2 * ((n+1 : ℕ) : ℝ) / t) ≤ ℓ / 8
  positiveLabels : 0 < labels
  pathCount : labels * p₀ ≤ 1
  pathScale : exp (-(d : ℝ) * ℓ / 128) ≤ p₀
  continuous : Continuous b
  radius : ∀ ω, ‖b ω‖ ≤ R
  nonneg : 0 ≤ K
  density : RotatedDensity ν b K
  tube : 2 * ((n+1 : ℕ) : ℝ) * (K * ((2*R)^n * (2*t)^(d-n))) ≤ p₀
  paths : ∀ u s, ¬ Good u s → ∃ P : Fin labels → Set Ω,
    ν ((⋃ j, P j)ᶜ) = 0 ∧ ∀ j ω, ω ∈ repeated (P j) (n+1) →
      Separated (samples b (n+1) ω) t →
      Nonempty (TrialLift X Z (T u) (samples b (n+1) ω) (exp (-ℓ / 4)))
  unit : ∀ u ω i, |point (T u) (samples b (n+1) ω) i| ≤ 1
  jointDensity : BoxDensity (μ.prod (iid ν (n+1)))
    (fun x => point (T x.1) (samples b (n+1) x.2)) jointK
  fiber : ℕ → Set (Point d (n+1))
  grid : ℕ → Fin N → Point d (n+1)
  approximation : ∀ U B, projectedRegular Z k U B → ∀ᶠ l in atTop,
    ∃ z ∈ fiber l, Close (exp (-ℓ / 8)) (point U B) z
  cover : ∀ l z, z ∈ fiber l → (∀ i, |z i| ≤ 2) →
    ∃ j, Close (exp (-ℓ / 8)) z (grid l j)
  gridCount : N * jointK * 6 ^ (d^2 + d*(n+1)) ≤ exp ((d : ℝ)^2 * ℓ / 256 + k * ℓ / 8)

variable [MeasurableSpace (Vec (n+1))] [OpensMeasurableSpace (Fin (n+1) → Ω)]
  {μ : Measure M} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {T : M → Mat d} {b : Ω → Vec d} {Good : M → S → Prop} {Z : ZeroFamily d (n+1) h p c}

/-- Construct the full set of probability estimates accepted by
`all_states` and the deterministic scalar lower-bound theorem. -/
def Inputs.toEstimates (I : Inputs X μ ν T b Good N Z) :
    Estimates μ (iid ν (n+1)) T (samples b (n+1)) Good N where
  p := I.p₀
  t := I.t
  δ := exp (-I.ℓ / 4)
  ρ := exp (-I.ℓ / 8)
  v := I.jointK * (6 * exp (-I.ℓ / 8)) ^ (d^2 + d*(n+1))
  t_pos := I.scale
  rho_small := I.small
  scale := scale_bound (Nat.succ_pos n) I.scale I.logScale
  gap := by
    apply probability_gap I.dim I.precision I.precisionLarge I.pathScale _ I.gridCount
    have hdim := I.dimension
    have hh := I.shared
    have hlarge := Nat.mul_le_mul_left (n+1) I.large
    have hd := I.dim
    subst d
    linarith only [hdim, hh, hlarge]
  unit := I.unit
  regular := projectedRegular Z I.k
  fiber := I.fiber
  grid := I.grid
  approx := I.approximation
  hit := I.cover
  cell := fun l j => cell_mass _ (exp_pos _).le I.jointDensity (I.grid l j)
  trial := by
    intro u s hbad
    obtain ⟨P, hP, hlifts⟩ := I.paths u s hbad
    have hn : n ≤ d := by rw [I.dim]; omega
    obtain ⟨j, hm, hcol⟩ := iid_pattern I.positiveLabels ((exp_pos _).le.trans I.pathScale)
      I.pathCount hP b I.continuous hn I.nonneg I.scale.le I.scaleUpper I.radius I.density I.tube
    refine ⟨repeated (P j) (n+1), hm, hcol, fun ω hω hs => ?_⟩
    obtain ⟨L⟩ := hlifts j ω hω hs
    exact L.realize (exp_pos _) I.scale hs I.dim I.large I.shared I.dimension

end Feasibility.BlockWitness
