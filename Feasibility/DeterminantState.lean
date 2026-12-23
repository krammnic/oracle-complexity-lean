import Feasibility.DeterminantCenter

/-! # A common terminal-state interface for either oracle model -/

noncomputable section
namespace Feasibility.Endpoint

open Progress Determinant Matrix
open scoped Matrix

/-- All vectors here are expressed relative to the ridge origin. The
stored tangent has value T at X and slope a. The cap slack has value
h at X and slope z. -/
structure State (d ι : Type*) where
  X : d → ℝ
  z : d → ℝ
  a : d → ℝ
  T : ℝ
  h : ℝ
  ρ : ι → ℝ
  r : ι → ℝ
  s : ι → ℝ
  hpos : 0 < h
  shift : ∀ i, 0 < ρ i
  reference : ∀ i, 0 < r i
  slack : ∀ i, 0 < s i

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {l : d → ℝ} {M : Matrix ι d ℝ} {U A : ℝ}

namespace State

variable (S : State d ι)

def slackAt (M : Matrix ι d ℝ) (y : d → ℝ) (i : ι) :=
  S.s i + (M *ᵥ (y - S.X)) i

def affineAt (y : d → ℝ) := S.T + S.a ⬝ᵥ (y - S.X)

def capAt (y : d → ℝ) := S.h + S.z ⬝ᵥ (y - S.X)

def value (l : d → ℝ) (M : Matrix ι d ℝ) (U A : ℝ) :=
  potential l M S.ρ S.r S.s (ridgeSq l S.X / 2) U A S.h S.T

def Centered (l : d → ℝ) (M : Matrix ι d ℝ) (A : ℝ) : Prop :=
  let g := gradient l S.X S.z S.a M S.r S.s A S.h
  g ⬝ᵥ (metric l M S.s S.z A S.h)⁻¹ *ᵥ g ≤ ξ^2

omit [DecidableEq d] [Fintype ι] in
/-- The nonpositive condition on the affine part can be discharged
by supplying the deleted tangent records. -/
theorem affine_nonpos {κ : Type*} [Fintype κ] (y : d → ℝ)
    (ρ r s t : κ → ℝ) (hρ : ∀ i, 0 < ρ i) (hr : ∀ i, 0 < r i)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, ρ i ≤ t i)
    (ha : S.affineAt y = ∑ i, (row 0 (ρ i) (r i) (s i) + slope 0 (r i) (s i) (t i))) :
    S.affineAt y ≤ 0 := by
  rw [ha]
  exact deleted_sum ρ r s t hρ hr hs ht

theorem comparison (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A)
    (hcenter : S.Centered l M A) (y : d → ℝ)
    (ht : ∀ i, S.ρ i ≤ S.slackAt M y i) (hh : 0 < S.capAt y)
    (ha : S.affineAt y ≤ 0) :
    S.value l M U A ≤ ridgeSq l y / 2 + cap U A (S.capAt y) +
      volume l (slackRows M (S.slackAt M y)) + 4*ξ^2/c := by
  have H := matrix_endpoint (T := S.T) hl (y-S.X) S.X S.z S.a M S.ρ S.r S.s
    (S.slackAt M y) S.shift S.reference S.slack ht hU hA S.hpos hh
    (fun i => by rw [slackAt, add_sub_cancel_left]) (by rw [capAt, add_sub_cancel_left])
    (by rw [affineAt, add_sub_cancel_left]) hcenter ha
  rw [add_sub_cancel] at H
  exact H

theorem comparison_one (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A)
    (hcenter : S.Centered l M A) (y : d → ℝ)
    (ht : ∀ i, S.ρ i ≤ S.slackAt M y i) (hh : 0 < S.capAt y)
    (ha : S.affineAt y ≤ 0) :
    S.value l M U A ≤ ridgeSq l y / 2 + cap U A (S.capAt y) +
      volume l (slackRows M (S.slackAt M y)) + 1 := by
  exact (S.comparison hl hU hA hcenter y ht hh ha).trans
    (add_le_add_left (show 4*ξ^2/c ≤ 1 by norm_num [ξ, c]) _)

end State

end Feasibility.Endpoint
