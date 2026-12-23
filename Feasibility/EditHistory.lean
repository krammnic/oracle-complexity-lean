import Feasibility.EditStep

/-!
# The equations of an iteration and the comparison invariant

The trajectory relation specifies the output point by the fixed recurrence.
It requires no value, path, gradient or centeredness certificates.
-/

noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress Endpoint Center
open scoped Matrix ComplexOrder

variable {d ι κ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]
    {l : d → ℝ} {M : Matrix d d ℝ} {U A : ℝ} {v : d → ℝ} {n : ℕ}

structure Trajectory (S : State d ι) (N : Matrix ι d ℝ) (l : d → ℝ) (A : ℝ)
    (M : Matrix d d ℝ) (T : State d ι) : Prop where
  model : Model (base S l N A) M
  position : T.X = S.X + iter S l N A M steps
  shift : T.ρ = S.ρ
  reference : T.r = S.r
  capNormal : T.z = S.z
  affineSlope : T.a = S.a
  slackAt : ∀ y, T.slackAt N y = S.slackAt N y
  affineAt : ∀ y, T.affineAt y = S.affineAt y
  capAt : ∀ y, T.capAt y = S.capAt y

variable {O : State d κ} {B : Matrix κ d ℝ} {S T W : State d ι} {N : Matrix ι d ℝ}

theorem trajectory (hm : Model (base S l N A) M) (h : Result S l N U A M T) :
    Trajectory S N l A M T :=
  ⟨hm,h.position,h.shift,h.reference,h.capNormal,h.affineSlope,h.slackAt,h.affineAt,h.capAt⟩

theorem Trajectory.unique (ht : Trajectory S N l A M T) (hw : Trajectory S N l A M W) :
    T = W := by
  have hx := ht.position.trans hw.position.symm
  have hz := ht.capNormal.trans hw.capNormal.symm
  have ha := ht.affineSlope.trans hw.affineSlope.symm
  have hr := ht.reference.trans hw.reference.symm
  have hp := ht.shift.trans hw.shift.symm
  have hs : T.s = W.s := by
    funext j
    have H := congrFun ((ht.slackAt W.X).trans (hw.slackAt W.X).symm) j
    simpa [State.slackAt,hx] using H
  have hh : T.h = W.h := by
    simpa [State.capAt,hx] using (ht.capAt W.X).trans (hw.capAt W.X).symm
  have hv : T.T = W.T := by
    simpa [State.affineAt,hx] using (ht.affineAt W.X).trans (hw.affineAt W.X).symm
  cases T
  cases W
  simp_all only [State.mk.injEq, and_self]

structure Safe (v : d → ℝ) (S : State d ι) (N : Matrix ι d ℝ) : Prop where
  rows : ∀ i, S.ρ i ≤ S.slackAt N v i
  affine : S.affineAt v ≤ 0

structure Bound (l : d → ℝ) (U A : ℝ) (v : d → ℝ) (n : ℕ) (S : State d ι)
    (N : Matrix ι d ℝ) : Prop extends Safe v S N where
  center : S.Centered l N A
  progress : α * n ≤ S.value l N U A

theorem Step.advance (h : Step O B S N l U A) (hold : Bound l U A v n O B)
    (hs : Safe v S N) (ht : Trajectory S N l A M T) : Bound l U A v (n+1) T N := by
  obtain ⟨W,hw,hv⟩ := h M ht.model
  have he := ht.unique (trajectory ht.model hw)
  subst T
  refine ⟨⟨?_,?_⟩,hw.centered,?_⟩
  · rw [hw.shift, hw.slackAt v]
    exact hs.rows
  · rw [hw.affineAt]
    exact hs.affine
  · rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact (add_le_add_right hold.progress _).trans hv

omit [DecidableEq d] [Fintype ι] in
theorem Safe.insert (hs : Safe v S N) (a : d → ℝ) (ha : 0 ≤ a ⬝ᵥ (v-S.X))
    {p : ℝ} (hp : 0 < p) : Safe v (addRow S p p p hp hp hp) (attach N a) := by
  refine ⟨?_,hs.affine⟩
  intro i
  cases i with
  | inl i => exact hs.rows i
  | inr _ => exact le_add_of_nonneg_right ha

omit [DecidableEq d] [Fintype ι] in
theorem safe_correct (a : d → ℝ) {p x y : ℝ} {hp : 0 < p} {hx : 0 < x} {hy : 0 < y}
    (hs : Safe v (addRow S p x y hp hx hy) (attach N a)) :
    Safe v (corrected S p x y hp hx hy) (attach N a) :=
  ⟨hs.rows,hs.affine⟩

omit [DecidableEq d] [Fintype ι] in
theorem safe_delete (a : d → ℝ) {p x y : ℝ} {hp : 0 < p} {hx : 0 < x} {hy : 0 < y}
    (hs : Safe v (addRow S p x y hp hx hy) (attach N a)) :
    Safe v (deleted S a p x y) N := by
  refine ⟨fun i => hs.rows (.inl i),?_⟩
  have ht : p ≤ y + a ⬝ᵥ (v-S.X) := hs.rows (.inr ())
  have H := deleted_tangent hp hx hy ht
  rw [slope_eq hx hy] at H
  have he : rel y (y + a ⬝ᵥ (v-S.X)) = scaled a y ⬝ᵥ (v-S.X) := by
    rw [rel,scaled,smul_dotProduct,smul_eq_mul,inv_mul_eq_div]
    field_simp
  rw [he] at H
  have ha : S.affineAt v ≤ 0 := hs.affine
  rw [State.affineAt] at ha
  change S.T + Endpoint.row 0 p x y + (S.a - coeff 0 x y • scaled a y) ⬝ᵥ (v-S.X) ≤ 0
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  linarith only [H,ha]

end Feasibility.Edits
