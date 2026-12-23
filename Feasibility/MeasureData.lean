import Feasibility.FreeSearch

/-! # Observable states are preserved by adding a cut -/
noncomputable section
namespace Feasibility.Free.Data.Observable
open Determinant Endpoint Edits Matrix
open scoped Matrix
variable {d ι U T : Type*} [MeasurableSpace T] [MeasurableSpace U] {P : T → Data d ι}

theorem comp (hP : Observable P) {f : U → T} (hf : Measurable f) :
    Observable (fun u => P (f u)) :=
  ⟨fun j => (hP.l j).comp hf,fun i j => (hP.M i j).comp hf,fun i => (hP.b i).comp hf,
    fun i => (hP.ρ i).comp hf,hP.H.comp hf,fun j => (hP.v j).comp hf,
    hP.U.comp hf,hP.A.comp hf⟩

theorem const (p : Data d ι) : Observable (fun _ : T => p) :=
  ⟨fun _ => measurable_const,fun _ _ => measurable_const,fun _ => measurable_const,
    fun _ => measurable_const,measurable_const,fun _ => measurable_const,measurable_const,
    measurable_const⟩

variable [Fintype d] [DecidableEq d] [Fintype ι]

theorem inv_entry {B : T → Matrix d d ℝ} (hB : ∀ j k, Measurable (fun t => B t j k))
    (j k : d) : Measurable (fun t => (B t)⁻¹ j k) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine (det (B := B) hB).inv.mul (det (B := fun t => (B t).updateRow k (Pi.single j 1)) ?_)
  intro r s
  by_cases h : r = k
  · simp only [updateRow_apply,if_pos h]; exact measurable_const
  · simp only [updateRow_apply,if_neg h]; exact hB _ _

theorem width (hP : Observable P) {x a : T → d → ℝ} (hx : Measurable x) (ha : Measurable a) :
    Measurable (fun t => (P t).width (x t) (a t)) := by
  have hi := inv_entry (B := fun t => (P t).mat (x t)) (hP.mat hx)
  simp only [Data.width,dual,mulVec,dotProduct]
  refine measurable_const.mul (Measurable.sqrt (Finset.measurable_sum _ fun j _ => ?_))
  exact (ha.eval (a := j)).mul (Finset.measurable_sum _ fun k _ => (hi j k).mul ha.eval)

theorem insert (hP : Observable P) (x a : T → d → ℝ) (hx : Measurable x)
    (ha : Measurable a) (hne : ∀ t, a t ≠ 0) :
    Observable (fun t => (P t).insert (x t) (a t) (hne t)) := by
  have hw := hP.width hx ha
  refine ⟨hP.l,?_,?_,?_,hP.H,hP.v,hP.U,hP.A⟩
  · rintro (i|u) j
    · exact hP.M i j
    · exact ha.eval (a := j)
  · rintro (i|u)
    · exact hP.b i
    · exact hw.sub (Finset.measurable_sum Finset.univ fun j _ =>
        (ha.eval (a := j)).mul (hx.eval (a := j)))
  · rintro (i|u)
    · exact hP.ρ i
    · exact hw

end Feasibility.Free.Data.Observable
