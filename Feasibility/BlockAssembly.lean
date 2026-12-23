import Feasibility.BlockJoint
import Feasibility.GridSystem
import Feasibility.BlockCubeNoise

/-!
# Simultaneous witnesses from one description of the guarded path

A single index b selects a polynomial system. Its values with the
parameters fixed give the local KKT equations and the graph constraints.
No differential, exceptional set, generic tilt or regularity of a
maximizer is part of the input.
-/
noncomputable section
namespace Feasibility.BlockWitness
open Set Filter Topology Function Real

variable {d r h p c B D : ℕ} {ℓ : ℝ}

structure Assembly (S : System d r h p c B D) (T : Mat d)
    (ω : Fin r → Cube.NoisyDraw d) (ℓ : ℝ) where
  sheets : Fin r → Sheet (Vec p) r (exp (-ℓ/4))
  levels : ∀ i, (sheets i).Level c
  b : Fin B
  shared : Vec h
  complement : Fin r → Vec r
  reconstruct : Fin r → Vec r → Vec d
  isometry : ∀ i, Isometry (reconstruct i)
  trial : ∀ i, ‖reconstruct i ((sheets i).u (sheets i).trial) +
    T (samples Cube.noisyVector r ω i)‖ ≤ exp (-ℓ/4)
  equations : ∀ η : Vec r, ∀ y : Fin r → LocalPair p c,
    (∀ i, (y i).1 ∈ (sheets i).D) →
    Joint.Formula (S.eqn b) (samples Cube.noisyVector r ω,shared,η,complement) y
      (fun i => (levels i).kkt η)
      (fun z i => reconstruct i ((sheets i).u (z i).1))

namespace Assembly
variable {S : System d r h p c B D} {T : Mat d} {ω : Fin r → Cube.NoisyDraw d}
    (V : Assembly S T ω ℓ)

include V in
def toKKTTrial :
    KKTTrial S.relation T (samples Cube.noisyVector r ω) (exp (-ℓ/4)) where
  sheets := V.sheets
  levels := V.levels
  a i x := V.reconstruct i ((V.sheets i).u x)
  error := V.trial
  displacement i x _ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    exact ((V.isometry i).dist_eq _ _).le
  family := by
    intro η x l hx U hu
    let y (i : Fin r) := (x i,l i)
    let θ : Joint.Params d r h := (samples Cube.noisyVector r ω,V.shared,η,V.complement)
    obtain ⟨J,hJ⟩ := S.onLines V.b (U,y,θ)
    have hf := V.equations η y (fun i => (hx i).1)
    have hk (i : Fin r) := ((V.levels i).kkt_derivative (hx i).1 η (l i)).1
    refine ⟨J,⟨V.b,(U,y,θ),rfl,rfl,?_,hJ⟩,Joint.blockForm hf hJ hk⟩
    exact hf.zero (fun i => (hx i).2) hu

include V in
def toTrialLift :
    TrialLift (Vec p) S.relation T (samples Cube.noisyVector r ω) (exp (-ℓ/4)) :=
  (V.toKKTTrial).toTrialLift

include V in
theorem realize {t : ℝ} {k : ℕ} (ht : 0 < t)
    (hs : Separated (samples Cube.noisyVector r ω) t)
    (hd : d = 2 * r) (hr : 4 ≤ r) (hh : 16 * h ≤ d ^ 2)
    (hk : k + r ^ 2 = d ^ 2 + d * r + h + r) :
    ∃ w : Fin r → Vec d, (∀ i, ‖w i + T (samples Cube.noisyVector r ω i)‖ ≤ 2 * exp (-ℓ/4)) ∧
      ∀ U : Mat d, (∀ i, U (samples Cube.noisyVector r ω i) = -w i) →
        projectedRegular S.relation k U (samples Cube.noisyVector r ω) :=
  (V.toKKTTrial).realize (exp_pos _) ht hs hd hr hh hk

end Assembly
end Feasibility.BlockWitness
