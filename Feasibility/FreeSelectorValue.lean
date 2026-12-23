import Feasibility.FreeSelectorData

/-! # The search potential as a function of its data and candidate point -/
noncomputable section
namespace Feasibility.Free.Data
open Determinant Endpoint Edits Matrix
open scoped Matrix
variable {d ι T : Type*} [MeasurableSpace T]
variable {P : T → Data d ι} {x : T → d → ℝ}

namespace Observable
variable [Fintype d]

theorem s (hP : Observable P) (hx : Measurable x) (i : ι) :
    Measurable (fun t => (P t).s (x t) i) := by
  simp only [Data.s, mulVec, dotProduct]
  refine (hP.b i).add (Finset.measurable_sum _ ?_)
  exact fun j _ => (hP.M i j).mul (measurable_pi_iff.mp hx j)

theorem h (hP : Observable P) (hx : Measurable x) :
    Measurable (fun t => (P t).h (x t)) := by
  simp only [Data.h, dotProduct]
  refine hP.H.add (Finset.measurable_sum _ ?_)
  exact fun j _ => (hP.v j).mul (measurable_pi_iff.mp hx j)

variable [Fintype ι]

theorem ok (hP : Observable P) (hx : Measurable x) :
    MeasurableSet {t | (P t).ok (x t)} := by
  simp only [Data.ok, Set.setOf_and, Set.setOf_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hP.s hx i)).inter
    (measurableSet_lt measurable_const (hP.h hx))

variable [DecidableEq d]

omit [Fintype ι] [Fintype d] in
theorem diag (hP : Observable P) (j k : d) :
    Measurable (fun t => diagonal (P t).l j k) := by
  by_cases he : j = k
  · subst k
    simp only [diagonal_apply_eq]
    exact hP.l j
  · simp only [diagonal_apply_ne _ he]
    exact measurable_const

theorem mat (hP : Observable P) (hx : Measurable x) (j k : d) :
    Measurable (fun t => (P t).mat (x t) j k) := by
  simp only [Data.mat, gram, Matrix.add_apply, Matrix.mul_apply,
    transpose_apply, slackRows, Matrix.of_apply]
  refine (hP.diag j k).add (Finset.measurable_sum _ ?_)
  exact fun i _ => ((hP.M i j).div (hP.s hx i)).mul ((hP.M i k).div (hP.s hx i))

omit [Fintype ι] in
theorem det {B : T → Matrix d d ℝ} (hB : ∀ j k, Measurable (fun t => B t j k)) :
    Measurable (fun t => (B t).det) := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ (fun σ _ => measurable_const.mul (Finset.measurable_prod _ ?_))
  exact fun j _ => hB (σ j) j

theorem value (hP : Observable P) (hx : Measurable x) :
    Measurable (fun t => (P t).value (x t)) := by
  have hd := det (B := fun t => (P t).mat (x t)) (hP.mat hx)
  have he := det (B := fun t => diagonal (P t).l) hP.diag
  simp only [Data.value, ridgeSq, barrier, volume, cap]
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · refine (Finset.measurable_sum _ ?_).div measurable_const
    exact fun j _ => (hP.l j).mul ((measurable_pi_iff.mp hx j).pow_const (2 : ℕ))
  · refine ((hd.div he).log.div measurable_const).add
      (measurable_const.mul (Finset.measurable_sum _ ?_))
    exact fun i _ => (hP.ρ i).log.sub (hP.s hx i).log
  · exact (hP.U.div (hP.h hx)).log.add (hP.A.div (hP.h hx))
end Observable

end Feasibility.Free.Data
