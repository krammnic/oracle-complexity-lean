import Feasibility.BlockCubePlane
import Feasibility.GateReady

/-!
# Guarded descriptions of stopped trial executions

The chart data describe the actual stopped runs of the step function
with the trial menu. Both the existence of runs on an open ball and the
exclusion of the larger annulus follow from the replay argument.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Real FixedReplay BlockWitness MeasureTheory Metric Gate
open scoped RealInnerProductSpace

variable {d n m q r H p c B D L a E : ℕ} {T : Mat d} {ℓ : ℝ} {S : Type*}
  {step : S → Action (Vec n) S} {R : Request d (Vec n) S}

structure Chart (step : S → Action (Vec n) S) (h : 2*d ≤ n) (ha : Admissible R T ℓ m q)
    (hd : d = 2*m) (p c L a E : ℕ) where
  u : Vec p → Vec m
  analytic : ∀ x, AnalyticAt ℝ u x
  zeros : ℕ
  collisions : ℕ
  branch : Cube.NoisyDraw d → Fin L → Branch u (Vec c) (Fin zeros) (Fin collisions)
  P : Cube.NoisyDraw d → Fin L → Fin a → (Fin p → ℝ) → ℝ
  guards : ∀ w j x, x ∈ (branch w j).W ↔ ∀ i, 0 < P w j i x
  degree : ∀ w j i, Grid.Poly E (P w j i)
  execution : ∀ w z, Replay step h T ℓ q R (Cube.noisyVector w) (ha.reconstruct hd w z) ↔
    ∃ j x, x ∈ (branch w j).path ∧ u x = z

namespace Chart
variable {h : 2*d ≤ n} {ha : Admissible R T ℓ m q} {hd : d = 2*m}
  (G : Chart step h ha hd p c L a E)

def toGuarded (hs : Scale d ℓ) (ht : SmallMatrix T)
    (hn : ¬ OneCut step (padded n T) centroid (exp (-ℓ)) ℓ m q R) :
    Guarded T m p c L a E ℓ where
  u := G.u
  analytic := G.analytic
  zeros := G.zeros
  collisions := G.collisions
  branch := G.branch
  P := G.P
  guards := G.guards
  degree := G.degree
  center := ha.center hd
  reconstruct := ha.reconstruct hd
  isometry := ha.isometry hd
  centered := ha.centered hd
  radius := radius d ℓ
  positive := hs.radius_pos
  small := hs.radius_le
  runs w z hz := (G.execution w z).mp (ha.runs hd hs step h w z hz)
  failed w j _ hx _ y hy := ha.failed hd hs ht hn hx ((G.execution w (G.u y)).mpr ⟨j,y,hy,rfl⟩)

def wires (w : Cube.NoisyDraw d) (j : Fin L) := Gate.Wires.build (G.P w j) (G.degree w j)

def free (y : Vec (p+(a+1))) := G.u (BlockWitness.Wires.base p (a+1) y)

def equations (w : Cube.NoisyDraw d) (j : Fin L) := (G.wires w j).joint (G.branch w j).g

def lagrangian (w : Cube.NoisyDraw d) (j : Fin L) (η : Vec m) (l : Vec (c+(a+1)))
    (y : Vec (p+(a+1))) :=
  (G.wires w j).output y + ⟪η,G.free y⟫ + ⟪l,G.equations w j y⟫

def localEqn (w : Cube.NoisyDraw d) (j : Fin L) (η : Vec m)
    (z : LocalPair (p+(a+1)) (c+(a+1))) : LocalPair (p+(a+1)) (c+(a+1)) :=
  (riesz _ (fderiv ℝ (G.lagrangian w j η z.2) z.1), G.equations w j z.1)

/-- One description index and one shared parameter vector work for
every tuple of columns carrying a given label. The complement of the
free normal is fully specified by the input matrix and these columns. -/
def concrete (s : System d m H (p+(a+1)) (c+(a+1)) B D) : Prop :=
  ∀ (j : Fin L) (ω : Fin m → Cube.NoisyDraw d),
    ∃ (b : Fin B) (shared : Vec H), ∀ (η : Vec m)
      (y : Fin m → LocalPair (p+(a+1)) (c+(a+1))) (U : Mat d),
      s.eqn b (U,y,samples Cube.noisyVector m ω,shared,η,fun i => ha.frozen hd (ω i)) =
        (fun i => G.localEqn (ω i) j η (y i),
         fun i => U (Cube.noisyVector (ω i)) + ha.reconstruct hd (ω i) (G.free (y i).1))

theorem guarded (hs : Scale d ℓ) (ht : SmallMatrix T)
    (hn : ¬ OneCut step (padded n T) centroid (exp (-ℓ)) ℓ m q R)
    {s : System d m H (p+(a+1)) (c+(a+1)) B D} (hg : G.concrete s) :
    (G.toGuarded hs ht hn).concrete s := by
  intro j ω x hx
  obtain ⟨b,v,hb⟩ := hg j ω
  exact ⟨b,v,fun i => ha.frozen hd (ω i),hb⟩

end Chart

def Model (step : S → Action (Vec n) S)
    (s : System d (r+1) H (p+(a+1)) (c+(a+1)) B D) (L E : ℕ) (ℓ : ℝ) (q : ℕ) :=
  ∀ u R, ∀ (ha : Admissible R (Cube.matrix u) ℓ (r+1) q) (hd : d = 2*(r+1)) (h : 2*d ≤ n),
    ∃ G : Chart step h ha hd p c L a E, G.concrete s

theorem paths (s : System d (r+1) H (p+(a+1)) (c+(a+1)) B D)
    (hn : 192 ≤ n) (hl : (n:ℝ) ≤ ℓ) (hr : r+1 = n/4) (hd : d = 2*(r+1))
    (hm : Model step s L E ℓ q) :
    BlockWitness.Paths s L ℓ
      (fun u => OneCut step (padded n (Cube.matrix u)) centroid (exp (-ℓ)) ℓ (r+1) q) := by
  obtain ⟨hd',_,_,hl',_⟩ := high_precision hn hl (α := 1) zero_lt_one
    (by rw [one_mul]; exact_mod_cast (show 8 ≤ n by omega)) hr hd
  have hs := Scale.of_log hd' hl'
  apply Guarded.ready s L E ℓ
  intro u R hu
  obtain ⟨G,hG⟩ := hm u R (admissible hu) hd (by omega)
  exact ⟨G.toGuarded hs (Cube.small hd' u) hu,G.guarded hs (Cube.small hd' u) hu hG⟩

end Feasibility.Survivors.Trial
