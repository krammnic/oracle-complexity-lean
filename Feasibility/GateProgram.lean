import Feasibility.GateSources
import Feasibility.GateBranch

/-!
# Compiling a bounded alternative of circuit runs into trial charts

The discrete choices for a fixed starting configuration pick a circuit and
a shared list of scalars. Analytic equality and noncollision checks need not
appear in the common polynomial description. A sign or strict inequality,
in contrast, must be checked in a gate of the library.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Gate Gate.Circuit Grid BlockWitness FixedReplay
variable {d n r h g a m D q L : ℕ} {ι S : Type} {T : Mat d} {ℓ : ℝ}
  {step : S → Action (Vec n) S} {R : Request d (Vec n) S}

/-- The residual checks do not choose orientations. A finite list of
equalities can be represented by a sum of squares, and a finite list of
noncollisions by a product. -/
structure Checks (p : ℕ) where
  eqn : Vec p → ℝ
  neq : Vec p → ℝ
  analytic : ∀ x, AnalyticAt ℝ eqn x
  regular : ∀ x, AnalyticAt ℝ neq x

def Checks.empty (p : ℕ) : Checks p :=
  ⟨fun _ => 0,fun _ => 1,fun _ => analyticAt_const,fun _ => analyticAt_const⟩

def Checks.extra {p : ℕ} (H : Checks p) (D : ℕ) : Extra p 0 1 1 D :=
  ⟨Fin.elim0,fun j => Fin.elim0 j,fun _ => H.eqn,fun _ => H.neq,
    fun _ => H.analytic,fun _ => H.regular⟩

abbrev total (g m : ℕ) := g*(m+1)+0+1

def template (hd : d = 2*r) (E : Finset (Fin d)) (C : Board d r h g a ι)
    (lib : ι → Graph (Fin a) m D) (b : CodeList g m D) :
    Template d r h (r+g) g (total g m) D where
  u := (ContinuousLinearMap.fst ℝ _ _).comp (layout r g).toContinuousLinearMap
  join := maskJoin hd E
  g t := vectorMap C lib b (layout r g) (pins t)
  test t := tests C lib b (layout r g) (pins t) ((Checks.empty _).extra D)
  rows t y ht hy := pins_degree C lib b t y ht hy
  guards t y ht hy := tests_joint C lib b (layout r g) (fun x => pins (t x))
    (fun _ => (Checks.empty _).extra D) y (pins_affine t y ht hy) (fun i => Fin.elim0 i)

structure Program (d r h g a L : ℕ) (ι : Type) where
  route : Fin L → Board d r h g a ι
  ordered : ∀ j, Earlier (route j)
  advice : Fin L → Vec h
  checks : Fin L → Cube.NoisyDraw d → Checks (r+g)

namespace Program
variable (P : Program d r h g a L ι) (lib : ι → Graph (Fin a) m D)
  {bound : 2*d ≤ n} {ha : Admissible R T ℓ r q} {hd : d = 2*r}

def source (j : Fin L) (w : Cube.NoisyDraw d) (v : Vec r) :=
  pins (Cube.noisyVector w,P.advice j,v)

/-- Semantics without sign certificates, critical points or geometry. -/
def Accepts (w : Cube.NoisyDraw d) (v z : Vec r) :=
  ∃ (j : Fin L) (y : Fin g → ℝ),
    Run (P.route j) lib ((P.source j w v).read z) y ∧
    (P.checks j w).eqn ((layout r g).symm (z,y)) = 0 ∧
    (P.checks j w).neq ((layout r g).symm (z,y)) ≠ 0

def Realizes (step : S → Action (Vec n) S) (bound : 2*d ≤ n)
    (ha : Admissible R T ℓ r q) (hd : d = 2*r) :=
  ∀ w z, Replay step bound T ℓ q R (Cube.noisyVector w) (ha.reconstruct hd w z) ↔
    P.Accepts lib w (ha.frozen hd w) z

def piece (w : Cube.NoisyDraw d) (v : Vec r) (k : Keys L g m D) :=
  let j := (key L g m D k).1
  branch (P.route j) lib (key L g m D k).2 (layout r g) (P.source j w v)
    ((P.checks j w).extra D) (P.ordered j)

theorem accepts_iff (w : Cube.NoisyDraw d) (v z : Vec r) :
    P.Accepts lib w v z ↔
    ∃ k x, x ∈ (P.piece lib w v k).path ∧ input (layout r g) x = z := by
  constructor
  · rintro ⟨j,y,hy,h₀,h₁⟩
    let x := (layout r g).symm (z,y)
    have he : layout r g x = (z,y) := (layout r g).apply_symm_apply _
    have hs : input (layout r g) x = z := congrArg Prod.fst he
    obtain ⟨b,hb⟩ := (run_iff (P.route j) lib (layout r g) (P.source j w v)
      ((P.checks j w).extra D) (P.ordered j) x).mpr
        ⟨by rw [hs,he]; exact hy, fun i => Fin.elim0 i,fun _ => h₀,fun _ => h₁⟩
    refine ⟨(key L g m D).symm (j,b),x,?_,hs⟩
    simpa only [piece, Equiv.apply_symm_apply] using hb
  · rintro ⟨k,x,hx,rfl⟩
    let j := (key L g m D k).1
    have hh := (run_iff (P.route j) lib (layout r g) (P.source j w v)
      ((P.checks j w).extra D) (P.ordered j) x).mp ⟨(key L g m D k).2,hx⟩
    refine ⟨j,(layout r g x).2,hh.1,?_⟩
    rw [input, Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hh.2.2.1 0,hh.2.2.2 0⟩

def chart (hs : P.Realizes lib step bound ha hd) :
    Chart step bound ha hd (r+g) g (L*Fintype.card (CodeList g m D)) (total g m) D where
  u := input (layout r g)
  analytic := input_analytic _
  zeros := g*m+1
  collisions := 1
  branch w := P.piece lib w (ha.frozen hd w)
  P w k := let j := (key L g m D k).1
           tests (P.route j) lib (key L g m D k).2 (layout r g)
             (P.source j w (ha.frozen hd w)) ((P.checks j w).extra D)
  guards _ _ := Circuit.guards _ _ _ _ _ _ _
  degree w k := let j := (key L g m D k).1
                tests_poly (P.route j) lib (key L g m D k).2 (layout r g)
                  (P.source j w (ha.frozen hd w)) ((P.checks j w).extra D)
  execution w z := (hs w z).trans (P.accepts_iff lib _ _ _)

end Program
end Feasibility.Survivors.Trial
