import Feasibility.BlockCubeChart
import Feasibility.BlockRecipeDegree

/-!
# Shared primal descriptions of the actual trial charts

Here a match means equality of output, projection, primal equations and
reconstruction only. The resulting joint equations have the required
degree and exactly the stationarity rows of the lifted chart.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Real FixedReplay BlockWitness MeasureTheory Metric
open scoped RealInnerProductSpace

variable {d n m q r H p c B D L a E : ℕ} {T : Mat d} {ℓ : ℝ} {S : Type*}
  {step : S → Action (Vec n) S} {R : Request d (Vec n) S}

/-- The explicit coordinate permutation as a linear map. -/
def linJoin (θ : Order d m) : Vec m × Vec m →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun z => join θ z.2 z.1
    map_add' := by
      intro x y
      apply PiLp.ext
      intro i
      obtain ⟨j,rfl⟩ := θ.surjective i
      cases j <;> simp [join_left,join_right]
    map_smul' := by
      intro x y
      apply PiLp.ext
      intro i
      obtain ⟨j,rfl⟩ := θ.surjective i
      cases j <;> simp [join_left,join_right] } : Vec m × Vec m →ₗ[ℝ] Vec d)

theorem linJoin_apply (θ : Order d m) (x v : Vec m) : linJoin θ (x,v) = join θ v x := rfl

def maskJoin (hd : d = 2*m) (E : Finset (Fin d)) : Vec m × Vec m →L[ℝ] Vec d :=
  if hp : E.card = m then linJoin (order hd hp) else 0

theorem maskJoin_eq {E : Finset (Fin d)} (hd : d = 2*m) (hp : E.card = m) (x v : Vec m) :
    maskJoin hd E (x,v) = join (order hd hp) v x := by rw [maskJoin,dif_pos hp,linJoin_apply]

namespace Chart
variable {h : 2*d ≤ n} {ha : Admissible R T ℓ m q} {hd : d = 2*m}
  (G : Chart step h ha hd p c L a E)
  {P : Fin B → Recipe d m H (p+(a+1)) (c+(a+1)) D}

def primal (P : Fin B → Recipe d m H (p+(a+1)) (c+(a+1)) D) : Prop :=
  ∀ (j : Fin L) (ω : Fin m → Cube.NoisyDraw d),
    ∃ (b : Fin B) (shared : Vec H), ∀ (η : Vec m) (i : Fin m) (y : Vec (p+(a+1))),
      let θ : Joint.Params d m H :=
        (samples Cube.noisyVector m ω,shared,η,fun k => ha.frozen hd (ω k))
      (P b).out i y = (G.wires (ω i) j).output y ∧
      (P b).u i y = G.free y ∧
      (P b).G i θ y = G.equations (ω i) j y ∧
      (P b).R i θ y = ha.reconstruct hd (ω i) (G.free y)

theorem concrete_of_primal (hD : 1 ≤ D) (hg : G.primal P) :
    G.concrete (Recipe.system P hD) := by
  intro j ω
  obtain ⟨b,v,hb⟩ := hg j ω
  refine ⟨b,v,?_⟩
  intro η y U
  let θ : Joint.Params d m H :=
    (samples Cube.noisyVector m ω,v,η,fun i => ha.frozen hd (ω i))
  apply Prod.ext
  · funext i
    have hl : (P b).lagrangian i θ (y i).2 = G.lagrangian (ω i) j η (y i).2 := by
      funext z
      obtain ⟨h₁,h₂,h₃,_⟩ := hb η i z
      change (P b).G i θ z = _ at h₃
      rw [Recipe.lagrangian,lagrangian,h₁,h₂,h₃]
    change (P b).localEqn i θ (y i) = G.localEqn (ω i) j η (y i)
    rw [Recipe.localEqn,localEqn,hl]
    exact Prod.ext rfl (hb η i (y i).1).2.2.1
  · funext i
    exact congrArg (U (Cube.noisyVector (ω i)) + ·) (hb η i (y i).1).2.2.2

end Chart

def PrimalModel (step : S → Action (Vec n) S)
    (P : Fin B → Recipe d (r+1) H (p+(a+1)) (c+(a+1)) D) (L E : ℕ) (ℓ : ℝ) (q : ℕ) :=
  ∀ u R, ∀ (ha : Admissible R (Cube.matrix u) ℓ (r+1) q) (hd : d = 2*(r+1)) (h : 2*d ≤ n),
    ∃ G : Chart step h ha hd p c L a E, G.primal P

theorem PrimalModel.model {P : Fin B → Recipe d (r+1) H (p+(a+1)) (c+(a+1)) D}
    (hD : 1 ≤ D) (hm : PrimalModel step P L E ℓ q) :
    Model step (Recipe.system P hD) L E ℓ q := by
  intro u R ha hd h
  obtain ⟨G,hG⟩ := hm u R ha hd h
  exact ⟨G,G.concrete_of_primal hD hG⟩

end Feasibility.Survivors.Trial
