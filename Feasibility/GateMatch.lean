import Feasibility.GateReady
import Feasibility.BlockRecipe

/-!
# Matching primal functions suffices

An abstract description need only reproduce the original level equations,
the lifted output, the projection and the reconstruction. Differentiating
equal functions supplies the stationarity equations.
-/
noncomputable section
namespace Feasibility
open BlockWitness BlockWitness.Cube

theorem BlockWitness.Recipe.local_of_primal {d r h p c D : ℕ} {δ : ℝ}
    (P : Recipe d r h p c D) (i : Fin r) (θ : Joint.Params d r h)
    (C : Sheet (Vec p) r δ) (L : C.Level c)
    (hf : ∀ y, P.out i y = C.f y) (hu : ∀ y, P.u i y = C.u y)
    (hG : ∀ y, P.G i θ y = L.G y) (z : LocalPair p c) :
    P.localEqn i θ z = L.kkt θ.2.2.1 z := by
  have e : P.lagrangian i θ z.2 = L.lagrangian θ.2.2.1 z.2 := by
    funext y
    simp only [Recipe.lagrangian, Sheet.Level.lagrangian,Sheet.objective,hf,hu,hG]
  rw [Recipe.localEqn, Sheet.Level.kkt, e, hG]

namespace Gate.Guarded
variable {d r h p c B D L n E F : ℕ} {ℓ : ℝ} {T : Mat d}
  (G : Guarded T r p c L n E ℓ)
  (P : Fin B → Recipe d r h (p+(n+1)) (c+(n+1)) D)

def Matches : Prop :=
  ∀ j : Fin L, ∃ (b : Fin B) (shared : Vec h), ∀ ω : Fin r → NoisyDraw d,
    ∃ v : Fin r → Vec r, ∀ (i : Fin r) (η : Vec r) (y : Vec (p+(n+1))),
      let θ : Joint.Params d r h := (samples noisyVector r ω,shared,η,v)
      let A := G.evaluation (ω i) j
      let u := G.u (BlockWitness.Wires.base p (n+1) y)
      (P b).out i y = A.output y ∧ (P b).u i y = u ∧
      (P b).G i θ y = A.joint (G.branch (ω i) j).g y ∧
      (P b).R i θ y = G.reconstruct (ω i) u

theorem concrete_of_matches (s : System d r h (p+(n+1)) (c+(n+1)) B F)
    (hs : ∀ b, s.eqn b = (P b).eqn) (hm : G.Matches P) : G.concrete s := by
  intro j ω x hx
  obtain ⟨b,shared,hb⟩ := hm j
  obtain ⟨v,hv⟩ := hb ω
  refine ⟨b,shared,v,fun η y U => ?_⟩
  rw [hs,Recipe.eqn]
  apply Prod.ext
  · funext i
    exact (P b).local_of_primal i (samples noisyVector r ω,shared,η,v)
      (G.extended G.evaluation (hx i)) (G.extendedLevel G.evaluation (hx i))
      (fun z => (hv i η z).1) (fun z => (hv i η z).2.1) (fun z => (hv i η z).2.2.1) _
  · funext i
    exact congrArg (U (noisyVector (ω i)) + ·) (hv i η (y i).1).2.2.2

end Gate.Guarded
end Feasibility
