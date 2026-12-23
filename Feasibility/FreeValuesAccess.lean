import Feasibility.FreeValuesLoop

/-! # Exact accounting for the value-only oracle program -/

noncomputable section
namespace Feasibility.Free.Values
open Reductions Lift
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]

abbrev Can (d : Type) [Fintype d] {Y : Type} :=
  @Access (V d) ℝ Y (fun _ => True)

omit [Fintype ι] [DecidableEq d] in
theorem samples [DecidableEq ι] (q : ι → V d) (s : Finset ι) :
    Can d (fun f => ((fun i => if i ∈ s then f (q i) else 0), s.card)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.not_mem_empty,if_false,Finset.card_empty]
    exact Access.done _
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi]
    have h := Access.ask (allowed:=fun _ => True) (A:=ℝ) (q i) trivial
      (fun a f => ((fun j => if j = i then a else if j ∈ s then f (q j) else 0),s.card))
      (fun a => ih.map (fun x j => if j = i then a else x j))
    convert h using 1
    funext f
    dsimp only
    congr 1
    funext j
    by_cases hj : j = i <;> simp [hj]

omit [DecidableEq d] in
theorem array [DecidableEq ι] (q : ι → V d) :
    Can d (fun f => ((fun i => f (q i)), Fintype.card ι)) := by
  simpa only [Finset.mem_univ,if_true,Finset.card_univ] using samples q Finset.univ

theorem differences (q : V d) (s : ℝ) :
    Can d (fun f => (Error.forward f q s,Fintype.card d+1)) := by
  let values := fun i => q + EuclideanSpace.single i s
  exact Access.ask q trivial
    (fun a f => ((WithLp.equiv 2 (d → ℝ)).symm (fun i => (f (values i) - a)/s),Fintype.card d))
    (fun a => (array values).map
      (fun w => (WithLp.equiv 2 (d → ℝ)).symm (fun i => (w i-a)/s)))

theorem run_access (o : V d) (D L δ : ℝ) (k : ℕ)
    (P : Data (d⊕Unit) ι) (y : V d) (F : ℝ) :
    Can d (fun f => (run f o D L δ k P y F, k*(Fintype.card d+2))) := by
  induction k generalizing ι y F with
  | zero =>
    simp only [run,Nat.zero_mul]
    exact Access.done y
  | succ k ih =>
    let q := point o y P
    let s := spacing o y P D L δ
    let tail := fun (g : V d) (u : ℝ) (f : V d → ℝ) =>
      let t := F-u
      let z := if t < theta P * P.h P.pick / 2 then
        run f o D L δ k (P.insert P.pick (dir g) (nonzero g)) y F
      else
        run f o D L δ k (P.decrease P.pick) (update y q g (2*L) (step P / t)) (F-step P)
      (z,k*(Fintype.card d+2))
    have ht (g : V d) (u : ℝ) : Can d (tail g u) := by
      dsimp only [tail]
      split <;> apply ih
    have H := (differences q s).bind
      (f := fun g f => ((tail g (f (trial q g L)) f).1,k*(Fintype.card d+2)+1))
      (fun g => Access.ask (trial q g L) trivial (tail g) (ht g))
    rw [Nat.succ_mul, show k*(Fintype.card d+2)+(Fintype.card d+2) =
      Fintype.card d+1+(k*(Fintype.card d+2)+1) by omega]
    exact H

end Feasibility.Free.Values
