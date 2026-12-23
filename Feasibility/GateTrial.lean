import Feasibility.GateBarrier
import Feasibility.BlockAssembly
import Feasibility.BlockPolynomial
import Feasibility.BlockLifted

/-!
# A trial label from a guarded description

Fix a failed block. The column is sampled first and kept fixed. In the
free coordinates any sufficiently small error is allowed. Hence Baire
selection is only used to produce *one* admissible trial for each column,
with no measurable selection requirement. The sets of columns carrying
each label cover the whole sample space.
-/
noncomputable section
namespace Feasibility.Gate
open Set Metric Real BlockWitness BlockWitness.Cube

variable {d r h p c B D L n E : ℕ} {ℓ : ℝ} {T : Mat d}

/-- Semantics of the paths of a single state. The zero and collision tests
may depend on this state without increasing the number of variables in a
description. The trial ball is needed only for selecting a germ. -/
structure Guarded (T : Mat d) (r p c L n E : ℕ) (ℓ : ℝ) where
  u : Vec p → Vec r
  analytic : ∀ x, AnalyticAt ℝ u x
  zeros : ℕ
  collisions : ℕ
  branch : NoisyDraw d → Fin L → Branch u (Vec c) (Fin zeros) (Fin collisions)
  P : NoisyDraw d → Fin L → Fin n → (Fin p → ℝ) → ℝ
  guards : ∀ w j x, x ∈ (branch w j).W ↔ ∀ i, 0 < P w j i x
  degree : ∀ w j i, Grid.Poly E (P w j i)
  center : NoisyDraw d → Vec r
  reconstruct : NoisyDraw d → Vec r → Vec d
  isometry : ∀ w, Isometry (reconstruct w)
  centered : ∀ w, reconstruct w (center w) = -T (noisyVector w)
  radius : ℝ
  positive : 0 < radius
  small : radius ≤ exp (-ℓ/4)
  runs : ∀ w z, z ∈ ball (center w) radius →
    ∃ j x, x ∈ (branch w j).path ∧ u x = z
  failed : ∀ w j x, u x ∈ ball (center w) radius → x ∈ (branch w j).path →
    ∀ y ∈ (branch w j).path, ¬ (exp (-ℓ/4)/2 < ‖u y-u x‖ ∧ ‖u y-u x‖ < exp (-ℓ/4))

namespace Guarded
variable (G : Guarded T r p c L n E ℓ)

def Selected (w : NoisyDraw d) (j : Fin L) (x : Vec p) :=
  G.u x ∈ ball (G.center w) G.radius ∧ x ∈ (G.branch w j).path ∧
    (G.branch w j).sheet x ⊆ closure ((G.branch w j).sheet x ∩ (G.branch w j).path)

theorem select (w : NoisyDraw d) : ∃ j x, G.Selected w j x :=
  Branch.select (G.branch w) G.analytic isOpen_ball
    ⟨_,mem_ball_self G.positive⟩ (G.runs w)

variable {w : NoisyDraw d} {j : Fin L} {x : Vec p} (hx : G.Selected w j x)

theorem error (hx : G.Selected w j x) :
    ‖G.reconstruct w (G.u x) + T (noisyVector w)‖ ≤ exp (-ℓ/4) := by
  rw [← sub_neg_eq_add, ← G.centered w, ← dist_eq_norm, (G.isometry w).dist_eq]
  exact (mem_ball.mp hx.1).le.trans G.small

def base (hx : G.Selected w j x) : Sheet (Vec p) r (exp (-ℓ/4)) :=
  trialSheet (G.branch w j) (G.P w j) (G.guards w j) (G.degree w j) G.analytic x
    hx.2.1 hx.2.2 (fun y hy => G.failed w j x hx.1 hx.2.1 y hy.2)

def level (hx : G.Selected w j x) : (G.base hx).Level c :=
  trialLevel (G.branch w j) (G.P w j) (G.guards w j) (G.degree w j) G.analytic x
    hx.2.1 hx.2.2 (fun y hy => G.failed w j x hx.1 hx.2.1 y hy.2)

abbrev Evaluation := ∀ w j, BlockWitness.Wires p (n+1) (score (G.P w j) E)


variable (s : System d r h (p+(n+1)) (c+(n+1)) B D) (W : G.Evaluation)

def extended (hx : G.Selected w j x) : Sheet (Vec (p+(n+1))) r (exp (-ℓ/4)) :=
  (W w j).sheet (C := G.base hx)

def extendedLevel (hx : G.Selected w j x) : (G.extended W hx).Level (c+(n+1)) :=
  (W w j).level (C := G.base hx) (G.level hx)

theorem extended_error (hx : G.Selected w j x) :
    ‖G.reconstruct w ((G.extended W hx).u (G.extended W hx).trial) +
      T (noisyVector w)‖ ≤ exp (-ℓ/4) := by
  unfold extended
  rw [(W w j).trial (C := G.base hx)]
  exact G.error hx

/-- Consistency with a single family of polynomial descriptions.
This is a condition on values of functions. No zeros or ranks for
the joint system are required. -/
def Uniform : Prop :=
  ∀ (j : Fin L) (ω : Fin r → NoisyDraw d) (x : Fin r → Vec p)
      (hx : ∀ i, G.Selected (ω i) j (x i)),
    ∃ (b : Fin B) (shared : Vec h) (v : Fin r → Vec r), ∀ (η : Vec r)
      (y : Fin r → LocalPair (p+(n+1)) (c+(n+1))) (U : Mat d),
      s.eqn b (U,y,samples noisyVector r ω,shared,η,v) =
        (fun i => (G.extendedLevel W (hx i)).kkt η (y i),
         fun i => U (noisyVector (ω i)) +
           G.reconstruct (ω i) ((G.extended W (hx i)).u (y i).1))

theorem cover (hu : G.Uniform s W) :
    ∃ P : Fin L → Set (NoisyDraw d), (∀ w, ∃ j, w ∈ P j) ∧
    ∀ j ω, ω ∈ repeated (P j) r →
      Nonempty (TrialLift (Vec (p+(n+1))) s.relation T
        (samples noisyVector r ω) (exp (-ℓ/4))) := by
  refine ⟨fun j => {w | ∃ x, G.Selected w j x},G.select,?_⟩
  intro j ω hω
  have hp (i : Fin r) : ∃ x, G.Selected (ω i) j x := hω i (mem_univ _)
  choose x hx using hp
  obtain ⟨b,shared,v,hb⟩ := hu j ω x hx
  let A : Assembly s T ω ℓ := {
    sheets := fun i => G.extended W (hx i)
    levels := fun i => G.extendedLevel W (hx i)
    b := b
    shared := shared
    complement := v
    reconstruct := fun i => G.reconstruct (ω i)
    isometry := fun i => G.isometry (ω i)
    trial := fun i => G.extended_error W (hx i)
    equations := fun η _ _ => Filter.Eventually.of_forall fun y U => hb η y U }
  exact ⟨A.toTrialLift⟩

theorem paths {S : Type*} (s : System d (r+1) h (p+(n+1)) (c+(n+1)) B D)
    (L nG : ℕ) (ℓ : ℝ) (Good : MatrixDraw d → S → Prop)
    (hg : ∀ u a, ¬ Good u a → ∃ G : Guarded (matrix u) (r+1) p c L n nG ℓ,
      ∃ W, G.Uniform s W) : BlockWitness.Paths s L ℓ Good := by
  intro u a ha
  obtain ⟨G,W,hu⟩ := hg u a ha
  obtain ⟨P,hall,hP⟩ := G.cover s W hu
  exact ⟨P,hall,fun j ω hω _ => hP j ω hω⟩

end Guarded
end Feasibility.Gate
