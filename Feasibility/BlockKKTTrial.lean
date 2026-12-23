import Feasibility.BlockKKT
import Feasibility.GateContinuation

/-!
# From guarded equations to the regular trial witness

The common family may depend on the description. It must contain the
joint equations from the local KKT systems and the graph equations.
The derivative of each local system, its rank, and a common regular tilt
are now derived from the guarded sheets.
-/
noncomputable section
namespace Feasibility.BlockWitness
open Set Function
variable {d r h p c m : ℕ} {δ : ℝ}

/-- The same analytic component that supplies dense collision-free replay
also supplies the twice differentiable coordinates for the tilt argument. -/
def Sheet.Level.ofAnalytic {C : Sheet (Vec p) m δ} {G : Vec p → Vec c}
    (L : Gate.Level C.D C.u G) (hf : ∀ x ∈ C.D, ContDiffAt ℝ 2 C.f x) :
    C.Level c where
  W := L.W
  G := G
  guards := L.guards
  component := L.component C.trial C.mem
  projection x hx := (L.projection x hx).contDiffAt
  equations x hx := (L.equations x hx).contDiffAt
  smooth := hf
  rank := L.rank

/-- The data shared by the r copies of a single failed pattern. The
family assumption tests actual zeros, allowing singular ones as well. -/
structure KKTTrial (Z : ZeroFamily d r h p c) (T : Mat d) (B : Fin r → Vec d) (δ : ℝ) where
  sheets : Fin r → Sheet (Vec p) r δ
  levels : ∀ i, (sheets i).Level c
  a : Fin r → Vec p → Vec d
  error : ∀ i, ‖a i (sheets i).trial + T (B i)‖ ≤ δ
  displacement : ∀ i x, x ∈ (sheets i).D →
    ‖a i x - a i (sheets i).trial‖ ≤ ‖(sheets i).u x - (sheets i).u (sheets i).trial‖
  family : ∀ (η : Vec r) (x : Fin r → Vec p) (l : Fin r → Vec c),
    (∀ i, x i ∈ (sheets i).D ∧ (levels i).kkt η (x i,l i) = 0) →
    ∀ U : Mat d, (∀ i, U (B i) = -a i (x i)) →
      ∃ J, Z U B J ∧ BlockForm J B (fun i => (levels i).jac (x i) η (l i))

namespace KKTTrial
variable {Z : ZeroFamily d r h p c} {T : Mat d} {B : Fin r → Vec d}
  (V : KKTTrial Z T B δ)

theorem lifted (η : Vec r) (x : Fin r → Vec p)
    (hx : ∀ i, (V.sheets i).Regular η (x i) ∧ x i ∈ (V.sheets i).D ∧
      IsMaxOn ((V.sheets i).objective η) (V.sheets i).D (x i))
    (U : Mat d) (hu : ∀ i, U (B i) = -V.a i (x i)) : Nonempty (LiftedZero Z U B) := by
  choose j hj using fun i => (hx i).1
  choose l hl using fun i =>
    (V.levels i).multiplier (hx i).2.1 (hj i).1 (hx i).2.2
  have hzero (i : Fin r) := (V.levels i).feasible (hx i).2.1
  have hk (i : Fin r) : (V.levels i).kkt η (x i,l i) = 0 := by
    simp [Sheet.Level.kkt,hl i,(hzero i).2]
  obtain ⟨J,hJ,hblk⟩ := V.family η x l (fun i => ⟨(hx i).2.1,hk i⟩) U hu
  exact ⟨{
    J := J
    zero := hJ
    K := fun i => (V.levels i).jac (x i) η (l i)
    blocks := hblk
    A := fun i => (fderiv ℝ (V.levels i).G (x i)).toLinearMap
    At := fun i => (V.levels i).adjoint (x i)
    H := fun i => (V.levels i).hessian (x i) η (l i)
    kkt := fun i => ((V.levels i).kkt_derivative (hx i).2.1 η (l i)).2
    adj := fun i => (V.levels i).adjoint_rule (x i)
    rows := fun i => (V.levels i).rows (hx i).2.1
    nondegenerate := fun i => (V.levels i).nondegenerate (hx i).2.1
      (hj i).1 (hj i).2.2 (hl i)
  }⟩

include V in
def toTrialLift : TrialLift (Vec p) Z T B δ :=
  TrialLift.ofCharts V.sheets (fun i => (V.levels i).charted)
    V.a V.error V.displacement V.lifted

include V in
theorem realize {t : ℝ} {k : ℕ} (hδ : 0 < δ) (ht : 0 < t) (hs : Separated B t)
    (hd : d = 2 * r) (hr : 4 ≤ r) (hh : 16 * h ≤ d ^ 2)
    (hk : k + r ^ 2 = d ^ 2 + d * r + h + r) :
    ∃ w : Fin r → Vec d, (∀ i, ‖w i + T (B i)‖ ≤ 2 * δ) ∧
      ∀ U : Mat d, (∀ i, U (B i) = -w i) → projectedRegular Z k U B :=
  V.toTrialLift.realize hδ ht hs hd hr hh hk

end KKTTrial
end Feasibility.BlockWitness
