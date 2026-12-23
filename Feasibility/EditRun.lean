import Feasibility.EditOrder

/-!
# Progress and comparison for any finite chain of concrete edits

The relation permits choices of active rows satisfying the numerical
tests. It only uses the comparison point for inserted halfspaces.
Intermediate affine, score, objective and gradient estimates are derived.
-/

noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress Endpoint Center
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]
    {l : d → ℝ} {M : Matrix d d ℝ} {U A : ℝ} {v : d → ℝ} {n : ℕ}

inductive Run (hl : ∀ j, 0 < l j) (U : ℝ) (hA : 0 ≤ A) (v : d → ℝ) :
    ℕ → {ι : Type} → [Fintype ι] → State d ι → Matrix ι d ℝ → Prop
  | start {ι : Type} [Fintype ι] [IsEmpty ι] (S : State d ι) (N : Matrix ι d ℝ)
      (ho : S.Centered l N A) (hval : 0 ≤ S.value l N U A) (hz : S.affineAt v ≤ 0) :
      Run hl U hA v 0 S N
  | reorder {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ} {S : State d ι} {N : Matrix ι d ℝ}
      (prior : Run hl U hA v n S N) (e : κ ≃ ι) :
      Run hl U hA v n (reState e S) (reRows e N)
  | insert {ι : Type} [Fintype ι] {n : ℕ} {S : State d ι} {N : Matrix ι d ℝ}
      {a : d → ℝ} {M : Matrix d d ℝ} {T : State d (ι ⊕ Unit)}
      (prior : Run hl U hA v n S N)
      (ha : a ≠ 0) (he : ∀ i, |err (S.r i) (S.s i)| ≤ h₀)
      (hv : 0 ≤ a ⬝ᵥ (v-S.X))
      (post : Trajectory (inserted hl S N ha) (attach N a) l A M T) :
      Run hl U hA v (n+1) T (attach N a)
  | correct {ι : Type} [Fintype ι] {n : ℕ} {S : State d ι} {N : Matrix ι d ℝ}
      {a : d → ℝ} {M : Matrix d d ℝ} {T : State d (ι ⊕ Unit)}
      {p x y : ℝ} {hp : 0 < p} {hx : 0 < x} {hy : 0 < y}
      (prior : Run hl U hA v n (addRow S p x y hp hx hy) (attach N a))
      (hE : h₀ ≤ |err x y|) (he : ∀ i, |err (S.r i) (S.s i)| ≤ |err x y|)
      (post : Trajectory (corrected S p x y hp hx hy) (attach N a) l A M T) :
      Run hl U hA v (n+1) T (attach N a)
  | delete {ι : Type} [Fintype ι] {n : ℕ} {S : State d ι} {N : Matrix ι d ℝ}
      {a : d → ℝ} {M : Matrix d d ℝ} {T : State d ι}
      {p x y : ℝ} {hp : 0 < p} {hx : 0 < x} {hy : 0 < y}
      (prior : Run hl U hA v n (addRow S p x y hp hx hy) (attach N a))
      (he : ∀ i, -h₀ ≤ err (S.r i) (S.s i)) (he' : err x y ≤ h₀)
      (hsmall : score l (slackRows (attach N a) (extend S.r x)) (.inr ()) ≤ β)
      (post : Trajectory (deleted S a p x y) N l A M T) :
      Run hl U hA v (n+1) T N
  | lower {ι : Type} [Fintype ι] {n : ℕ} {S : State d ι} {N : Matrix ι d ℝ}
      {M : Matrix d d ℝ} {T : State d ι}
      (prior : Run hl U hA v n S N)
      (post : Trajectory (lowered S hA) N l A M T) :
      Run hl U hA v (n+1) T N

variable {ι : Type} [Fintype ι] {S : State d ι} {N : Matrix ι d ℝ}
    {hl : ∀ j, 0 < l j} {hA : 0 ≤ A}

theorem Run.bound (H : Run hl U hA v n S N) (hU : 0 < U) :
    Bound l U A v n S N := by
  induction H with
  | start S N ho hval hz =>
    exact ⟨⟨fun i => isEmptyElim i, hz⟩,ho,by simpa using hval⟩
  | reorder prior e ih => exact ih.reorder e
  | insert prior ha he hv post ih =>
    exact (insertion_step hl hU hA _ _ ha ih.center he).advance ih
      (ih.toSafe.insert _ hv (shift_pos (gram_pos hl _) ha)) post
  | correct prior hE he post ih =>
    exact (correction_step hl hU hA _ _ _ _ _ _ _ _ _ ih.center hE he).advance ih
      (safe_correct _ ih.toSafe) post
  | delete prior he he' hsmall post ih =>
    exact (deletion_step hl hU hA _ _ _ _ _ _ _ _ _ ih.center he he' hsmall).advance ih
      (safe_delete _ ih.toSafe) post
  | lower prior post ih =>
    exact (cap_step hl hU hA _ _ ih.center).advance ih ⟨ih.rows,ih.affine⟩ post

theorem Run.comparison (H : Run hl U hA v n S N) (hU : 0 < U) (hh : 0 < S.capAt v) :
    α * n ≤ ridgeSq l v / 2 + cap U A (S.capAt v) +
      volume l (slackRows N (S.slackAt N v)) + 4*ξ^2/c := by
  have E := H.bound hU
  exact E.progress.trans (S.comparison hl hU hA E.center v E.rows hh E.affine)

end Feasibility.Edits
