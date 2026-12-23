import Feasibility.GateChecked
import Feasibility.GateMachine
import Feasibility.GateCompile

/-!
# Compilation of individual paths to an accepting program

Each machine path and oracle label sequence determines a routed board.
The compiled query coordinates, viewed as functions of independent
variables and outputs, recover the oracle equality and collision tests.
The word containing the query length is discrete and fixed on a path.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Gate BlockWitness FixedReplay

variable {d r n q h g a m D k L : ℕ} {ι S : Type}

structure Image (d r n q h g a : ℕ) (ι : Type) where
  board : Board d r h g a ι
  ordered : board.Earlier
  θ : Vec h
  point : Cube.NoisyDraw d → Vec r → Fin q → Vec (r+g) → Vec n
  analytic : ∀ w v i x, AnalyticAt ℝ (point w v i) x

namespace Image
variable (I : Image d r n q h g a ι) (lib : ι → Graph (Fin a) m D)

def Exec (w : Cube.NoisyDraw d) (v z : Vec r) (y : Fin g → ℝ) :=
  Circuit.Run I.board lib ((pins (Cube.noisyVector w,I.θ,v)).read z) y

def Maps (w : Cube.NoisyDraw d) (v z : Vec r) (l : ℕ) (W : Fin q → Vec n) :=
  ∃ y, I.Exec lib w v z y ∧
    ∀ i : Fin q, i.val < l → I.point w v i ((layout r g).symm (z,y)) = W i

def points (w : Cube.NoisyDraw d) (v : Vec r) (i : ℕ) : Vec (r+g) → Vec n :=
  if hi : i < q then I.point w v ⟨i,hi⟩ else fun _ => 0

theorem points_analytic (w : Cube.NoisyDraw d) (v : Vec r) (i : ℕ) (x : Vec (r+g)) :
    AnalyticAt ℝ (I.points w v i) x := by
  unfold points
  split
  · exact I.analytic _ _ _ _
  · exact analyticAt_const

@[simp] theorem points_fin (w : Cube.NoisyDraw d) (v : Vec r) (i : Fin q) :
    I.points w v i.val = I.point w v i := dif_pos i.isLt

def residual (w : Cube.NoisyDraw d) (v : Vec r) (A : Slots (Vec n) k)
    (J : Fin q → Label d k) (l : ℕ) :=
  Checks.oracle A J (I.points w v) (I.points_analytic w v) l

end Image

open scoped Classical in
def Checks.validity {p : ℕ} (P : Prop) : Checks p :=
  ⟨fun _ => if P then 0 else 1,fun _ => 1,
    fun _ => analyticAt_const,fun _ => analyticAt_const⟩

theorem Checks.validity_iff {p : ℕ} (P : Prop) (x : Vec p) :
    (validity P).Holds x ↔ P := by
  by_cases hp : P <;> simp [Holds,validity,hp]

abbrev Alternatives (d q k L : ℕ) := Fin L × (Fin q → Label d k)

def pack (d q k L : ℕ) := (Fintype.equivFin (Alternatives d q k L)).symm

theorem packed_count (d q k L : ℕ) :
    Fintype.card (Alternatives d q k L) = L*(k+(4*d+1))^q := by
  simp only [Alternatives,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,label_card]

variable {u b : ℕ} {κ : Type}
  (P : Fin L → Path n q u b κ)
  (A : Slots (Vec n) k) (V : Cube.NoisyDraw d → Vec r)
  (F : Fin L → (Fin q → Label d k) → Image d r n q h g a ι)

def assembled : Program d r h g a (Fintype.card (Alternatives d q k L)) ι where
  route t := (F (pack d q k L t).1 (pack d q k L t).2).board
  ordered t := (F (pack d q k L t).1 (pack d q k L t).2).ordered
  advice t := (F (pack d q k L t).1 (pack d q k L t).2).θ
  checks t w := let j := (pack d q k L t).1
                let J := (pack d q k L t).2
                (Checks.validity (P j).valid).conj
                  ((F j J).residual w (V w) A J (P j).length)

theorem assembled_iff (lib : ι → Graph (Fin a) m D) (w : Cube.NoisyDraw d) (z : Vec r) :
    (assembled P A V F).Accepts lib w (V w) z ↔
      ∃ (j : Fin L) (J : Fin q → Label d k) (y : Fin g → ℝ),
        (P j).valid ∧ (F j J).Exec lib w (V w) z y ∧
        ((F j J).residual w (V w) A J (P j).length).Holds ((layout r g).symm (z,y)) := by
  constructor
  · rintro ⟨t,y,hr,he,hn⟩
    let j := (pack d q k L t).1
    let J := (pack d q k L t).2
    have hc : ((assembled P A V F).checks t w).Holds ((layout r g).symm (z,y)) := ⟨he,hn⟩
    change ((Checks.validity (P j).valid).conj
      ((F j J).residual w (V w) A J (P j).length)).Holds _ at hc
    rw [Checks.conj_iff,Checks.validity_iff] at hc
    exact ⟨j,J,y,hc.1,hr,hc.2⟩
  · rintro ⟨j,J,y,hv,hr,hc⟩
    let t := (pack d q k L).symm (j,J)
    refine ⟨t,y,?_,?_⟩
    · simpa only [t,Program.source,assembled,Equiv.apply_symm_apply] using
        (show (F j J).Exec lib w (V w) z y from hr)
    · change ((assembled P A V F).checks t w).Holds ((layout r g).symm (z,y))
      simp only [assembled,t,Equiv.apply_symm_apply,Checks.conj_iff,Checks.validity_iff]
      exact ⟨hv,hc⟩

end Feasibility.Survivors.Trial
