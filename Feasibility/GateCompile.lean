import Feasibility.GateProgram
import Feasibility.GateIndex

/-!
# A single global polynomial family for all label choices and all states

The index is just a coordinate mask, a finite circuit with its routing,
and the output certificates for its gates. No advice value or transcript
address occurs in this index.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Gate BlockWitness FixedReplay
variable {d n r h g a m D q L : ℕ} {ι S : Type} [Fintype ι] {T : Mat d} {ℓ : ℝ}
  {step : S → Action (Vec n) S} {R : Request d (Vec n) S}

abbrev count (d r h g a : ℕ) (ι : Type) [Fintype ι] := Fintype.card (Index d r h g a ι)

def entry (hd : d = 2*r) (h g : ℕ) (lib : ι → Graph (Fin a) m D)
    (k : Keys (count d r h g a ι) g m D) :
    Recipe d r h ((r+g)+(total g m+1)) (g+(total g m+1)) (2*D+3) :=
  let t := key (count d r h g a ι) g m D k
  let j := (Fintype.equivFin (Index d r h g a ι)).symm t.1
  (template hd j.1 j.2 lib t.2).recipe

def family (hd : d = 2*r) (h g : ℕ) (lib : ι → Graph (Fin a) m D) :=
  Recipe.system (entry hd h g lib) (by omega)

set_option maxHeartbeats 1200000 in
theorem Program.primal (P : Program d r h g a L ι) (lib : ι → Graph (Fin a) m D)
    {bound : 2*d ≤ n} {ha : Admissible R T ℓ r q} {hd : d = 2*r}
    (hs : P.Realizes lib step bound ha hd) :
    (P.chart lib hs).primal (entry hd h g lib) := by
  intro k ω
  let j := (key L g m D k).1
  let b := (key L g m D k).2
  let idx := Fintype.equivFin (Index d r h g a ι)
  let u := (key (count d r h g a ι) g m D).symm (idx (R.plane,P.route j),b)
  have he : entry hd h g lib u = (template hd R.plane (P.route j) lib b).recipe := by
    simp only [entry, u, idx, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  refine ⟨u,P.advice j,?_⟩
  intro η i y
  rw [he]
  refine ⟨rfl,rfl,rfl,?_⟩
  exact maskJoin_eq hd ha.size _ _

/-- The sole simulation condition concerns which normal vectors admit a
stopped run. A separate circuit, with its own shared advice, may be used
on each discrete alternative. -/
def Simulates (step : S → Action (Vec n) S) (lib : ι → Graph (Fin a) m D)
    (d r h g L q : ℕ) (ℓ : ℝ) :=
  ∀ u R, ∀ (ha : Admissible R (Cube.matrix (d := d) u) ℓ r q) (hd : d = 2*r) (bound : 2*d ≤ n),
    ∃ P : Program d r h g a L ι, P.Realizes lib step bound ha hd

theorem compile (hd : d = 2*(r+1)) (lib : ι → Graph (Fin a) m D)
    (hs : Simulates step lib d (r+1) h g L q ℓ) :
    Model step (family hd h g lib) (L*Fintype.card (CodeList g m D)) D ℓ q := by
  apply PrimalModel.model
  intro u R ha hd' bound
  obtain ⟨P,hP⟩ := hs u R ha hd' bound
  exact ⟨P.chart lib hP,P.primal lib hP⟩

end Feasibility.Survivors.Trial
