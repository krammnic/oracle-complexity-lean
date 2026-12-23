import Feasibility.BlockLines
import Feasibility.BlockKKTTrial

/-!
# Block form of the differential from the values of the equations

Keep the trial columns, the shared parameters, the tilt and the complementary
coordinates fixed. The first group of equations is local to each trial, and
the second group depends affinely on the matrix through its action on the
trial columns. Differentiation along lines is sufficient to identify all
the blocks needed by the rank argument.
-/
noncomputable section
namespace Feasibility.BlockWitness.Joint
open Set Filter Topology Function

variable {d r h p c : ℕ}

abbrev Params (d r h : ℕ) := (Fin r → Vec d) × Vec h × Vec r × (Fin r → Vec r)

/-- Local dependence need only hold near the selected trial coordinates.
The graph correction R can depend arbitrarily on the primal variables. -/
def Formula (f : Variables d r h (LocalPair p c) → Equations d r (LocalPair p c))
    (θ : Params d r h) (x : Fin r → LocalPair p c)
    (K : Fin r → LocalPair p c → LocalPair p c)
    (R : (Fin r → LocalPair p c) → Fin r → Vec d) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ U, f (U,y,θ) = (fun i => K i (y i), fun i => U (θ.1 i) + R y i)

variable {f : Variables d r h (LocalPair p c) → Equations d r (LocalPair p c)}
    {θ : Params d r h} {x : Fin r → LocalPair p c}
    {K : Fin r → LocalPair p c → LocalPair p c}
    {R : (Fin r → LocalPair p c) → Fin r → Vec d}
    {U : Mat d} {J : Differential d r h p c}

theorem Formula.zero (hf : Formula f θ x K R) (hk : ∀ i, K i (x i) = 0)
    (hu : ∀ i, U (θ.1 i) = - R x i) : f (U,x,θ) = 0 := by
  rw [hf.self_of_nhds U]
  exact Prod.ext (funext hk) (funext fun i => by simp [hu])

theorem line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u)

theorem along (hf : Formula f θ x K R) (hJ : Differential.OnLines f (U,x,θ) J)
    (V : Mat d) (z : Fin r → LocalPair p c) :
    HasDerivAt (fun t : ℝ =>
      ((fun i => K i (x i + t • z i)), fun i => (U + t • V) (θ.1 i) + R (x + t • z) i) :
      ℝ → Equations d r (LocalPair p c)) (J (V,z,0)) 0 := by
  have ht : Tendsto (fun t : ℝ => x + t • z) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x z).continuousAt.tendsto
  apply (hJ (V,z,0)).congr_of_eventuallyEq
  filter_upwards [ht.eventually hf] with t h
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Pi.add_apply, Pi.smul_apply]
    using (h (U + t • V)).symm

theorem first (hf : Formula f θ x K R) (hJ : Differential.OnLines f (U,x,θ) J)
    (hk : ∀ i, DifferentiableAt ℝ (K i) (x i))
    (V : Mat d) (z : Fin r → LocalPair p c) (i : Fin r) :
    (J (V,z,0)).1 i = fderiv ℝ (K i) (x i) (z i) := by
  let π : Equations d r (LocalPair p c) →L[ℝ] LocalPair p c :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  have h := π.hasFDerivAt.comp_hasDerivAt 0 (along hf hJ V z)
  have h' := (hk i).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv (x i) (z i)) (by simp)
  exact h.unique h'

theorem second (hf : Formula f θ x K R) (hJ : Differential.OnLines f (U,x,θ) J)
    (V : Mat d) (z : Fin r → LocalPair p c) (i : Fin r) :
    (J (V,z,0)).2 i = V (θ.1 i) + (J (0,z,0)).2 i := by
  let π : Equations d r (LocalPair p c) →L[ℝ] Vec d :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have h := π.hasFDerivAt.comp_hasDerivAt 0 ((along hf hJ V z).sub (along hf hJ 0 z))
  have hv : HasDerivAt (fun t : ℝ => t • V (θ.1 i)) (V (θ.1 i)) 0 := by
    simpa using line_deriv 0 (V (θ.1 i))
  apply sub_eq_iff_eq_add.mp
  have hh := h.congr_of_eventuallyEq (f₁ := fun t : ℝ => t • V (θ.1 i)) (by
    filter_upwards with t
    change t • V (θ.1 i) = ((U + t • V) (θ.1 i) + R (x + t • z) i) -
      ((U + t • (0 : Mat d)) (θ.1 i) + R (x + t • z) i)
    simp [LinearMap.add_apply,LinearMap.smul_apply])
  exact hh.unique hv

theorem blockForm (hf : Formula f θ x K R) (hJ : Differential.OnLines f (U,x,θ) J)
    (hk : ∀ i, DifferentiableAt ℝ (K i) (x i)) :
    BlockForm J θ.1 (fun i => (fderiv ℝ (K i) (x i)).toLinearMap) :=
  fun V z => Prod.ext (funext (first hf hJ hk V z)) (funext (second hf hJ V z))

end Feasibility.BlockWitness.Joint
