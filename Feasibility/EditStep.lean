import Feasibility.EditPost
import Feasibility.CenterEdit

/-!
# One complete successful edit and recentering

The distinguished row is last. S stores the remaining rows together
with all scalar and affine data of the incoming state. The same proof
applies to any admissible fixed matrix throughout recentering.
-/

noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress Endpoint Center
open scoped Matrix ComplexOrder

variable {d ι κ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]
    {l : d → ℝ} {M : Matrix d d ℝ} {U A : ℝ}

omit [Fintype ι] in
theorem extend_pos {v : ι → ℝ} {x : ℝ} (hv : ∀ i, 0 < v i) (hx : 0 < x)
    (i : ι ⊕ Unit) : 0 < extend v x i := by
  cases i with
  | inl i => exact hv i
  | inr _ => exact hx

def addRow (S : State d ι) (p x y : ℝ) (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) :
    State d (ι ⊕ Unit) where
  X := S.X
  z := S.z
  a := S.a
  T := S.T
  h := S.h
  ρ := extend S.ρ p
  r := extend S.r x
  s := extend S.s y
  hpos := S.hpos
  shift := extend_pos S.shift hp
  reference := extend_pos S.reference hx
  slack := extend_pos S.slack hy

def inserted (hl : ∀ j, 0 < l j) (S : State d ι) (N : Matrix ι d ℝ)
    {a : d → ℝ} (ha : a ≠ 0) : State d (ι ⊕ Unit) :=
  let p := shift (gram l (slackRows N S.r)) a
  let hp := shift_pos (gram_pos hl (slackRows N S.r)) ha
  addRow S p p p hp hp hp

def deleted (S : State d ι) (a : d → ℝ) (p x y : ℝ) : State d ι :=
  { S with a := retain S.a a x y, T := S.T + Endpoint.row 0 p x y }

def corrected (S : State d ι) (p x y : ℝ) (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) :
    State d (ι ⊕ Unit) :=
  let x' := if 0 ≤ err x y then x/(1+w) else x*(1+w)
  addRow S p x' y hp (by
    have := wpos
    unfold x'
    split <;> positivity) hy

def lowered (S : State d ι) (hA : 0 ≤ A) : State d ι :=
  { S with h := nextCap A S.h, hpos := (cap_bounds hA S.hpos).1 }

def Step (O : State d κ) (B : Matrix κ d ℝ) (S : State d ι) (N : Matrix ι d ℝ)
    (l : d → ℝ) (U A : ℝ) : Prop :=
  ∀ M, Model (base S l N A) M →
    ∃ T : State d ι, Result S l N U A M T ∧ O.value l B U A + α ≤ T.value l N U A

theorem Step.run {O : State d κ} {B : Matrix κ d ℝ} {S : State d ι} {N : Matrix ι d ℝ}
    (hs : Step O B S N l U A) (hl : ∀ j, 0 < l j) :
    ∃ T : State d ι, Result S l N U A (base S l N A) T ∧
      O.value l B U A + α ≤ T.value l N U A :=
  hs _ (Model.self (base_pos hl S N A))

theorem insertion_step (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A)
    (S : State d ι) (N : Matrix ι d ℝ) {a : d → ℝ} (ha : a ≠ 0)
    (ho : S.Centered l N A) (he : ∀ i, |err (S.r i) (S.s i)| ≤ h₀) :
    Step S N (inserted hl S N ha) (attach N a) l U A := by
  intro M hm
  exact Center.edit .insertion S N (inserted hl S N ha) (attach N a) hl hU hA hm ho
    (insertion_compare hl N a S.s _ S.z A S.h)
    (insertion_gradient hl S.X S.z S.a N ha S.r S.s A S.h S.reference S.slack
      (fun i => (abs_le.mp (he i)).1))
    (insertion_gain hl N ha S.ρ S.r S.s _ U A S.h S.T (fun i => (abs_le.mp (he i)).2))

theorem deletion_step (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A)
    (S : State d ι) (N : Matrix ι d ℝ) (a : d → ℝ) (p x y : ℝ)
    (hp : 0 < p) (hx : 0 < x) (hy : 0 < y)
    (ho : (addRow S p x y hp hx hy).Centered l (attach N a) A)
    (he : ∀ i, -h₀ ≤ err (S.r i) (S.s i)) (he' : err x y ≤ h₀)
    (hsmall : score l (slackRows (attach N a) (extend S.r x)) (.inr ()) ≤ β) :
    Step (addRow S p x y hp hx hy) (attach N a) (deleted S a p x y) N l U A := by
  intro M hm
  exact Center.edit .deletion _ _ _ _ hl hU hA hm ho
    (deletion_compare hl N a S.r S.s S.z A S.h S.reference S.slack he hx hy he' hsmall)
    (deletion_gradient hl S.X S.z S.a N a S.r S.s x y A S.h S.reference S.slack he hx hy he' hsmall)
    (deletion_gain hl N a S.ρ S.r S.s p x y _ U A S.h S.T he he' hsmall)

theorem correction_step (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A)
    (S : State d ι) (N : Matrix ι d ℝ) (a : d → ℝ) (p x y : ℝ)
    (hp : 0 < p) (hx : 0 < x) (hy : 0 < y)
    (ho : (addRow S p x y hp hx hy).Centered l (attach N a) A)
    (hE : h₀ ≤ |err x y|) (he : ∀ i, |err (S.r i) (S.s i)| ≤ |err x y|) :
    Step (addRow S p x y hp hx hy) (attach N a) (corrected S p x y hp hx hy)
      (attach N a) l U A := by
  intro M hm
  refine Center.edit .correction _ _ _ _ hl hU hA hm ho ?_
    (correction_gradient hl S.X S.z S.a N a S.r S.s x y A S.h hx hy)
    (correction_gain hl N a S.ρ S.r S.s p x y _ U A S.h S.T hx hE he)
  intro v
  have H := form_nonneg (base_pos hl (addRow S p x y hp hx hy) (attach N a) A) v
  exact le_mul_of_one_le_left H (by norm_num)

theorem cap_step (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A)
    (S : State d ι) (N : Matrix ι d ℝ) (ho : S.Centered l N A) :
    Step S N (lowered S hA) N l U A := by
  intro M hm
  exact Center.edit .cap _ _ _ _ hl hU hA hm ho
    (cap_compare hl N S.s S.z hA S.hpos)
    (cap_gradient_change hl S.X S.z S.a N S.r S.s hA S.hpos)
    (cap_gain l N S.ρ S.r S.s _ S.T hU hA S.hpos).2

end Feasibility.Edits
