import Feasibility.GateRegular
import Feasibility.BlockCubePrimal
import Feasibility.GateTemplate

/-!
# The source wires of a trial circuit

Only four types of input are needed. The column and the complementary
coordinates vary by trial. The advice vector is shared across trials.
The free coordinates vary on a local branch.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Gate Gate.Circuit Grid BlockWitness

abbrev Pin (d r h : ℕ) := Fin r ⊕ Fin d ⊕ Fin h ⊕ Fin r
abbrev CodeList (g m D : ℕ) := Fin g → Code m D
abbrev Board (d r h g a : ℕ) (ι : Type) := Circuit (Pin d r h) ι g a
abbrev Index (d r h g a : ℕ) (ι : Type) := Finset (Fin d) × Board d r h g a ι

def layout (r g : ℕ) : Layout (r+g) r g :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Vec,Module.finrank_prod])

variable {d r h g a m D : ℕ} {ι : Type}
def pins (t : Gate.Context d r h) : Sources (Pin d r h) r where
  A := Sum.elim (fun i => EuclideanSpace.proj i) (fun _ => 0)
  b := Sum.elim (fun _ => 0) (Sum.elim (fun i => t.1 i)
    (Sum.elim (fun i => t.2.1 i) (fun i => t.2.2 i)))

theorem pins_affine {I : Type} (t : (I → ℝ) → Gate.Context d r h)
    (y : (I → ℝ) → Vec (r+g)) (ht : VectorPoly 1 t) (hy : VectorPoly 1 y)
    (i : Pin d r h ⊕ Fin g) :
    Poly 1 (fun x => (pins (t x)).wires (layout r g) (y x) i) := by
  have hz := hy.map (layout r g).toLinearEquiv.toLinearMap
  rcases i with ((i | i | i | i) | i)
  · exact (hz.fst.coord i).add ((Poly.const 0).up (by decide))
  · exact ((Poly.const 0).up (by decide : 0 ≤ 1)).add (ht.fst.coord i)
  · exact ((Poly.const 0).up (by decide : 0 ≤ 1)).add (ht.snd.fst.coord i)
  · exact ((Poly.const 0).up (by decide : 0 ≤ 1)).add (ht.snd.snd.coord i)
  · exact hz.snd (LinearMap.proj i)

theorem pins_degree (C : Board d r h g a ι) (L : ι → Graph (Fin a) m D) (q : CodeList g m D)
    {I : Type} (t : (I → ℝ) → Gate.Context d r h) (y : (I → ℝ) → Vec (r+g))
    (ht : VectorPoly 1 t) (hy : VectorPoly 1 y) :
    VectorPoly D (fun x => vectorMap C L q (layout r g) (pins (t x)) (y x)) := by
  apply VectorPoly.vec
  intro i
  exact poly_affine C L q i (fun x => (pins (t x)).wires (layout r g) (y x))
    (pins_affine t y ht hy)

abbrev Keys (B g m D : ℕ) := Fin (B*Fintype.card (CodeList g m D))
def key (B g m D : ℕ) : Keys B g m D ≃ Fin B × CodeList g m D :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])

theorem index_card [Fintype ι] (d r h g a : ℕ) :
    Fintype.card (Index d r h g a ι) =
      2^d * (Fintype.card ι * (r+(d+(h+r))+g)^a)^g := by
  simp [Index, Board, Circuit, Pin, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_sum, Fintype.card_fin]

end Feasibility.Survivors.Trial
