import Feasibility.CenterLoop

/-! # From an edit at the old center to the next centered state -/
noncomputable section
namespace Feasibility.Center
open Matrix Progress Determinant Endpoint
open scoped Matrix ComplexOrder

variable {d ι κ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]
variable {A U : ℝ} {l : d → ℝ} {M : Matrix d d ℝ}

/-- The output is pinned to the concrete fixed-length recurrence. The
equalities at arbitrary test points allow comparison certificates to be
carried unchanged across the recentering loop. -/
structure Result (S : State d ι) (l : d → ℝ) (N : Matrix ι d ℝ)
    (U A : ℝ) (M : Matrix d d ℝ) (T : State d ι) : Prop where
  centered : T.Centered l N A
  distance : primal (base S l N A) (T.X-S.X) < 1/1000
  position : T.X = S.X + iter S l N A M steps
  value : T.value l N U A = valueAt S l N U A (iter S l N A M steps)
  legal : ∀ i, Local S N (iter S l N A M i)
  shift : T.ρ = S.ρ
  reference : T.r = S.r
  capNormal : T.z = S.z
  affineSlope : T.a = S.a
  slackAt : ∀ y, T.slackAt N y = S.slackAt N y
  affineAt : ∀ y, T.affineAt y = S.affineAt y
  capAt : ∀ y, T.capAt y = S.capAt y

/-- The pre-edit and post-edit row types may differ. The three
edit-specific inputs are a one-sided metric comparison, a bound on
the change in the gradient, and a gain at the old center. -/
theorem edit (e : Edit) (O : State d κ) (B : Matrix κ d ℝ)
    (S : State d ι) (N : Matrix ι d ℝ)
    (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A)
    (hm : Model (base S l N A) M) (ho : O.Centered l B A)
    (hcomp : ∀ v : d → ℝ, v ⬝ᵥ base O l B A *ᵥ v ≤ 4*(v ⬝ᵥ base S l N A *ᵥ v))
    (hchange : dual (base S l N A) (initial S l N A - initial O l B A) ≤ perturbation e)
    (hgain : O.value l B U A + gain e ≤ S.value l N U A) :
    ∃ T : State d ι, Result S l N U A M T ∧ O.value l B U A + α ≤ T.value l N U A := by
  have hg := grad_bound (base_pos hl O B A) (base_pos hl S N A) e
    (initial O l B A) (initial S l N A) hcomp ho hchange
  obtain ⟨hd,hc,hv⟩ := recentered hm hl hU hA hg hgain
  let v := iter S l N A M steps
  have hx : Local S N v := inside hm hl hA hg steps
  let T := moved S N v hx
  refine ⟨T, ?_, hv⟩
  refine ⟨?_,?_,rfl,rfl,inside hm hl hA hg,rfl,rfl,rfl,rfl,
    moved_slack hx,moved_affine hx,moved_cap hx⟩
  · have hh := (Real.sqrt_le_iff.mp hc).2
    exact hh
  · change primal (base S l N A) (S.X+v-S.X) < 1/1000
    rw [add_sub_cancel_left]
    exact hd

end Feasibility.Center
