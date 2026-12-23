import Feasibility.EfficientAcceleration

/-!
# Arithmetic of the smooth problem rule outside the controller

The same coefficients, query and gain are shared by all coordinate
expressions. Charge even an unused candidate and direction. The oracle
and the controller's maintenance work have separate accounts.
-/
noncomputable section
namespace Feasibility.Efficient.Lift.Mix
open Free (V)
open Free.Lift (spatial dir update)
open Edits.Controller (Reply)
open BlockPrecision (Expr)
open BlockPrecision.Expr

variable {d : Type} [Fintype d]

def squares (g : V d) : List d → Expr
  | [] => word 0
  | i :: is => add (mul (word (g i)) (word (g i))) (squares g is)

omit [Fintype d] in
theorem squares_cost (g : V d) (s : List d) : (squares g s).cost = 2*s.length := by
  induction s with
  | nil => rfl
  | cons i is ih => simp only [squares, Expr.cost, ih, List.length_cons]; omega

omit [Fintype d] in
theorem squares_value (g : V d) (s : List d) :
    (squares g s).eval = (s.map fun i => g i ^ 2).sum := by
  induction s with
  | nil => rfl
  | cons i is ih => simp [squares, eval, ih, sq]

variable [DecidableEq d] {P : Params d}

theorem norm_sq (g : V d) :
    (squares g Finset.univ.toList).eval = ‖g‖^2 := by
  rw [squares_value, ← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

def ratio (R : Frame P) :=
  quotient (word R.B.S.h) (add (word R.B.S.h) (word P.A))

def qcoord (R : Frame P) (i : d) :=
  let t := word (ratio R).eval
  add (mul (sub (word 1) t) (word (R.y i)))
    (mul t (add (word (P.o i)) (word (R.B.S.X (.inl i)))))

def point (R : Frame P) := Fast.vector (qcoord R)

theorem ratio_value (R : Frame P) : (ratio R).eval = theta R := by
  rw [ratio, Fast.div_eval]
  rfl

theorem point_value (R : Frame P) : point R = query R := by
  ext i
  change (qcoord R i).eval = _
  simp [qcoord, ratio_value, eval, query, spatial]
  rw [mul_add]
  rfl

def gainWord (R : Frame P) (a : ℝ × V d) :=
  add (sub (word R.F) (word a.1))
    (quotient (squares a.2 Finset.univ.toList) (mul (word 2) (word P.L)))

def threshold (R : Frame P) :=
  quotient (mul (word (ratio R).eval) (word R.B.S.h)) (word 2)

def direction (a : ℝ × V d) : d ⊕ Unit → Expr :=
  Sum.elim (fun i => sub (word 0) (word (a.2 i))) (fun _ => word 1)

def normal (a : ℝ × V d) := fun j => (direction a j).eval

omit [Fintype d] [DecidableEq d] in
theorem normal_value (a : ℝ × V d) : normal a = dir a.2 := by
  ext i
  cases i <;> simp [normal, direction, dir, eval]

def reply (R : Frame P) (a : ℝ × V d) : Reply (d ⊕ Unit) :=
  if (gainWord R a).eval < (threshold R).eval then
    .insert (normal a) (by rw [normal_value]; exact Free.Lift.nonzero _)
  else .lower

theorem gain_value (R : Frame P) (a : ℝ × V d) :
    (gainWord R a).eval = gain R a := by
  simp [gainWord, eval, norm_sq, gain, Fast.div_eval]
  intro h
  simp [h]

theorem reply_value (R : Frame P) (a : ℝ × V d) : reply R a = decision R a := by
  have ht : (threshold R).eval = theta R * R.B.S.h/2 := by
    simp [threshold, Fast.div_eval, eval, ratio_value]
  simp only [reply, ht, gain_value, decision, normal_value]

def decrement (R : Frame P) :=
  mul (mul (word Progress.w) (word (ratio R).eval)) (word R.B.S.h)

def fraction (R : Frame P) (a : ℝ × V d) :=
  quotient (word (decrement R).eval) (word (gainWord R a).eval)

def coordinate (R : Frame P) (a : ℝ × V d) (i : d) :=
  let b := word (fraction R a).eval
  let r := word (Fast.reciprocal P.L).eval
  let target := sub (word (point R i)) (mul r (word (a.2 i)))
  add (mul (sub (word 1) b) (word (R.y i))) (mul b target)

def capWord (R : Frame P) := sub (word R.F) (word (decrement R).eval)

theorem decrement_value (R : Frame P) : (decrement R).eval = dec R := by
  simp [decrement, eval, ratio_value, dec_eq]

theorem candidate_value (R : Frame P) (a : ℝ × V d) :
    Fast.vector (coordinate R a) = update R.y (query R) a.2 P.L (dec R / gain R a) := by
  ext i
  change (coordinate R a i).eval = _
  simp [coordinate, point_value, fraction, Fast.reciprocal, Fast.div_eval, eval,
    decrement_value, gain_value, update, one_div]

def lower (R : Frame P) (a : ℝ × V d) (T : TurnAt R a) : Bool :=
  match T with
  | .next _ _ lowered _ _ _ _ _ => lowered

def output (R : Frame P) (a : ℝ × V d) (b : Bool) : V d × ℝ :=
  if b then (Fast.vector (coordinate R a), (capWord R).eval) else (R.y, R.F)

theorem output_value (R : Frame P) (a : ℝ × V d) :
    output R a (lower R a (act R a)) = ((step R a).y, (step R a).F) := by
  unfold step
  cases act R a with
  | next C asks lowered link save law shape preserve =>
    cases lowered <;>
      simp [output, lower, applyTurn, candidate_value, capWord, eval, decrement_value]

/-- One test for the problem branch and one for the controller's
lowering flag. All arithmetic is priced by the scalar expression syntax. -/
def work (R : Frame P) (a : ℝ × V d) :=
  (ratio R).cost + (gainWord R a).cost + (threshold R).cost + 1 +
  (decrement R).cost + (fraction R a).cost + (Fast.reciprocal P.L).cost +
  (capWord R).cost + 1 + (∑ i, (direction a i).cost) +
  ∑ i, ((qcoord R i).cost + (coordinate R a i).cost)

theorem work_eq (R : Frame P) (a : ℝ × V d) :
    work R a = 20 + 14 * Fintype.card d := by
  simp [work, ratio, gainWord, threshold, decrement, fraction, Fast.reciprocal,
    capWord, qcoord, coordinate, Expr.cost, squares_cost, Fintype.sum_sum_type, direction]
  omega

theorem step_spec (hd : 0 < Fintype.card d) (R : Frame P) (O : V d → ℝ × V d) :
    let a := O (point R)
    point R = query R ∧ reply R a = decision R (O (query R)) ∧
      output R a (lower R a (act R a)) =
        ((step R (O (query R))).y, (step R (O (query R))).F) ∧
      work R a ≤ 34 * Fintype.card d := by
  dsimp only
  rw [point_value, reply_value, output_value, work_eq]
  exact ⟨rfl,rfl,rfl,by omega⟩

end Feasibility.Efficient.Lift.Mix
