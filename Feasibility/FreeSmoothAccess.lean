import Feasibility.FreeSmooth
import Feasibility.FreeOraclesAccess

/-! # Exact first-order access for both smooth programs -/
noncomputable section
namespace Feasibility.Free.Lift
open Reductions Acceleration
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
abbrev Can (d : Type) [Fintype d] {Y : Type} :=
  @Access (V d) (ℝ × V d) Y (fun _ => True)

theorem loop_access (o : V d) (L : ℝ) (k : ℕ) (P : Data (d⊕Unit) ι) (y : V d) (F : ℝ) :
    Can d (fun O => let r := loop O o L k P y F; (r.1,r.2.length)) := by
  induction k generalizing ι y F with
  | zero => exact Access.done y
  | succ k ih =>
    let q := point o y P
    let tail := fun (r : ℝ × V d) (O : V d → ℝ × V d) =>
      let t := F-r.1+‖r.2‖^2/(2*L)
      let s := if t < theta P * P.h P.pick / 2 then
        loop O o L k (P.insert P.pick (dir r.2) (nonzero r.2)) y F
      else
        loop O o L k (P.decrease P.pick) (update y q r.2 L (step P / t)) (F-step P)
      (s.1,s.2.length)
    apply Access.ask q trivial tail
    intro r
    dsimp only [tail]
    split <;> apply ih

theorem plain_access (o : V d) (D L δ : ℝ) :
    Can d (fun O => plain O o D L δ) := by
  dsimp only [plain,basic]
  split
  · rename_i h
    exact Access.ask (allowed:=fun _ => True) (A:=ℝ × V d) o trivial
      (fun r O => let s := loop O o L (budget (Fintype.card d) (D*Real.sqrt (L/δ))) (start h.1 h.2.1 h.2.2.1) o r.1; (s.1,s.2.length)) (fun _ => loop_access _ _ _ _ _ _)
  · exact Access.done _

omit [DecidableEq d] in
theorem run_access (o : V d) (L : ℝ) (k : ℕ) :
    Can d (fun O => (run (fun z => (O z).2) L o k,k)) := by
  induction k with
  | zero => exact Access.done (o,o)
  | succ k ih =>
    let q := fun s : V d × V d => mix (weight L k) (increment L k) s.1 s.2
    exact ih.bind (f := fun s O => let g := (O (q s)).2;
                                    ((q s - L⁻¹ • g, s.2 - increment L k • g),1))
      (fun s => Access.one (allowed:=fun _ => True) (q s) trivial
        (fun (a : ℝ × V d) => (q s - L⁻¹ • a.2, s.2 - increment L k • a.2)))

omit [DecidableEq d] in
theorem blocks_access (o : V d) (L q : ℝ) (k : ℕ) :
    Can d (fun O => (repeatBlocks (fun z => (O z).2) L q o k,k*Iteration.budget (4*q))) := by
  induction k with
  | zero => simpa only [repeatBlocks,zero_mul] using
      (Access.done (X:=V d) (A:=ℝ × V d) (allowed:=fun _ => True) o)
  | succ k ih =>
    rw [Nat.succ_mul]
    exact ih.bind (f := fun s O =>
      ((run (fun z => (O z).2) L s (Iteration.budget (4*q))).1,Iteration.budget (4*q)))
      (fun s => (run_access s _ _).map Prod.fst)

theorem strong_access (o : V d) (D L μ δ : ℝ) :
    Can d (fun O => strong O o D L μ δ) := by
  dsimp only [strong,Acceleration.solve]
  split
  · split
    · exact (run_access _ _ _).map Prod.fst
    · exact blocks_access _ _ _ _
  · exact plain_access _ _ _ _

end Feasibility.Free.Lift
