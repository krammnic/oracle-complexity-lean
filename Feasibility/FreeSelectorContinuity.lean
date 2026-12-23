import Feasibility.FreeSelectorData

/-! # Continuity of the potential on its open feasible domain -/
noncomputable section
namespace Feasibility.Free.Data
open Determinant Endpoint Edits Matrix TopologicalSpace
open scoped Matrix ComplexOrder
variable {d ι : Type*} [Fintype d] (P : Data d ι)

theorem continuous_s (i : ι) : Continuous (fun x => P.s x i) := by
  simp only [s, mulVec, dotProduct]
  exact continuous_const.add (continuous_finset_sum _ (fun j _ =>
    continuous_const.mul (continuous_apply j)))

theorem continuous_h : Continuous P.h := by
  unfold h dotProduct
  exact continuous_const.add (continuous_finset_sum _ (fun j _ =>
    continuous_const.mul (continuous_apply j)))

variable [Fintype ι]

theorem isOpen_ok : IsOpen {x | P.ok x} := by
  simp only [ok, Set.setOf_and, Set.setOf_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (P.continuous_s i)).inter
    (isOpen_lt continuous_const P.continuous_h)

variable [DecidableEq d]

theorem continuousOn_mat (j k : d) : ContinuousOn (fun x => P.mat x j k) {x | P.ok x} := by
  simp only [mat, gram, Matrix.add_apply, Matrix.mul_apply,
    transpose_apply, slackRows, Matrix.of_apply]
  refine continuousOn_const.add (continuousOn_finset_sum _ ?_)
  intro i _
  exact (continuousOn_const.div (P.continuous_s i).continuousOn
    (fun _ hx => (hx.1 i).ne')).mul (continuousOn_const.div
      (P.continuous_s i).continuousOn (fun _ hx => (hx.1 i).ne'))

theorem continuousOn_det : ContinuousOn (fun x => (P.mat x).det) {x | P.ok x} := by
  simp only [Matrix.det_apply']
  refine continuousOn_finset_sum _ (fun σ _ =>
    continuousOn_const.mul (continuousOn_finset_prod _ ?_))
  exact fun j _ => P.continuousOn_mat (σ j) j

theorem continuousOn_value : ContinuousOn P.value {x | P.ok x} := by
  have he : (diagonal P.l).det ≠ 0 := (PosDef.diagonal P.hl).det_pos.ne'
  have hv := (P.continuousOn_det.div continuousOn_const (fun _ _ => he)).log
    (fun y _ => div_ne_zero (P.posdef y).det_pos.ne' he)
  have hc : ContinuousOn (fun x => P.U / P.h x) {x | P.ok x} :=
    continuousOn_const.div P.continuous_h.continuousOn (fun _ hy => hy.2.ne')
  unfold value ridgeSq barrier volume cap
  refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
  · refine (continuousOn_finset_sum _ ?_).div_const _
    exact fun j _ => continuousOn_const.mul ((continuous_apply j).continuousOn.pow 2)
  · refine (hv.div_const _).add (continuousOn_const.mul (continuousOn_finset_sum _ ?_))
    exact fun i _ => continuousOn_const.sub
      ((P.continuous_s i).continuousOn.log (fun _ hy => (hy.1 i).ne'))
  · exact (hc.log (fun _ hy => div_ne_zero P.hU.ne' hy.2.ne')).add
      (continuousOn_const.div P.continuous_h.continuousOn (fun _ hy => hy.2.ne'))

/-- Strict improvements can be witnessed on one fixed dense sequence. -/
theorem exists_dense_lt {x : d → ℝ} (hx : P.ok x) {a : ℝ} (ha : P.value x < a) :
    ∃ i, P.ok (denseSeq (d → ℝ) i) ∧ P.value (denseSeq (d → ℝ) i) < a := by
  have ho : IsOpen {y | P.ok y ∧ P.value y < a} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro y hy
    have hu := P.isOpen_ok.mem_nhds hy.1
    exact Filter.inter_mem hu ((P.continuousOn_value.continuousAt hu) (gt_mem_nhds hy.2))
  exact (denseRange_denseSeq (d → ℝ)).exists_mem_open ho ⟨x, hx, ha⟩

end Feasibility.Free.Data
