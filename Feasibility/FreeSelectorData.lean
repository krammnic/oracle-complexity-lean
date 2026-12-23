import Feasibility.FreeInsert
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Measurable families of search states

The parameter may be an entire input, a history of replies, or a random seed.
The row and column types stay fixed within each family. -/
noncomputable section
namespace Feasibility.Free.Data
variable {d ι T : Type*} [MeasurableSpace T]

/-- Every numerical coordinate of the potential is measurable. -/
structure Observable (P : T → Data d ι) : Prop where
  l : ∀ j, Measurable (fun t => (P t).l j)
  M : ∀ i j, Measurable (fun t => (P t).M i j)
  b : ∀ i, Measurable (fun t => (P t).b i)
  ρ : ∀ i, Measurable (fun t => (P t).ρ i)
  H : Measurable (fun t => (P t).H)
  v : ∀ j, Measurable (fun t => (P t).v j)
  U : Measurable (fun t => (P t).U)
  A : Measurable (fun t => (P t).A)

end Feasibility.Free.Data
