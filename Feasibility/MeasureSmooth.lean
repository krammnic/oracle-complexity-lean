import Feasibility.FreeSmooth
import Feasibility.MeasureSmoothState
import Feasibility.MeasureSmoothAcceleration
import Feasibility.MeasureData

/-! # Joint measurability of both smooth query strategies

The induction uses arbitrary measurable parameters so it can be applied
again after adjoining a new oracle reply. In particular, past replies need
not be consistent with a smooth objective or even with one another. -/

noncomputable section
namespace Feasibility.Free.Lift
open Reductions Acceleration

variable {d T : Type} [Fintype d] [MeasurableSpace T]
private abbrev Reply (d : Type) [Fintype d] := ℝ × V d
private abbrev Solver (d : Type) [Fintype d] := (V d → Reply d) → V d × ℕ

private theorem after_query {q : T → V d} (hq : Measurable q)
    {k : T × Reply d → Solver d} (hk : SmoothFamily d k) :
    SmoothFamily d (fun t O => let r := k (t,O (q t)) O; (r.1,r.2+1)) := by
  have ha : SmoothFamily d (fun t O => (O (q t),1)) :=
    Adaptive.one q hq (fun _ => trivial) (fun _ a => a) measurable_snd
  exact (ha.bind (fun t a => k (t,a)) hk).congr (by
    intro t O
    dsimp only
    rw [Nat.add_comm])

private theorem branch {p : T → Prop} [DecidablePred p] (hp : MeasurableSet {t | p t})
    {k l : T → Solver d} (hk : SmoothFamily d k) (hl : SmoothFamily d l) :
    SmoothFamily d (fun t O => if p t then k t O else l t O) := by
  apply Adaptive.split p hp
  · exact (hk.comp measurable_subtype_coe).congr fun t _ => (if_pos t.property).symm
  · exact (hl.comp measurable_subtype_coe).congr fun t _ => (if_neg t.property).symm

variable [DecidableEq d] {ι : Type} [Fintype ι]

theorem loop_adaptive {o y : T → V d} {F : T → ℝ} {P : T → Data (d ⊕ Unit) ι}
    (ho : Measurable o) (hy : Measurable y) (hF : Measurable F) (hP : Data.Observable P)
    (L : ℝ) (k : ℕ) :
    SmoothFamily d (fun t O => ((loop O (o t) L k (P t) (y t) (F t)).1,k)) := by
  induction k generalizing T ι with
  | zero => exact Adaptive.done y hy
  | succ k ih =>
    let q := fun t => point (o t) (y t) (P t)
    have hq : Measurable q := measurable_point ho hy hP hP.pick
    let a := fun s : T × Reply d => F s.1 - s.2.1 + ‖s.2.2‖^2 / (2 * L)
    have ha : Measurable a := measurable_test L (hF.comp measurable_fst) measurable_snd
    let b := fun t => theta (P t) * (P t).h (P t).pick / 2
    have hb : Measurable b :=
      ((measurable_theta hP hP.pick).mul (hP.h hP.pick)).div measurable_const
    have hc := measurableSet_lt ha (hb.comp measurable_fst)
    have ho' : Measurable (fun s : T × Reply d => o s.1) := ho.comp measurable_fst
    have hP' : Data.Observable (fun s : T × Reply d => P s.1) := hP.comp measurable_fst
    have hi := hP'.insert _ (fun s => dir s.2.2) hP'.pick (measurable_dir measurable_snd.snd)
      (fun s => nonzero s.2.2)
    have hj := hP'.decrease hP'.pick
    have hh := measurable_step hP' hP'.pick
    have hu := measurable_update (hy.comp measurable_fst) (hq.comp measurable_fst)
      measurable_snd.snd (measurable_const (a := L)) (hh.div ha)
    have h1 := ih ho' (hy.comp measurable_fst) (hF.comp measurable_fst) hi
    have h2 := ih ho' hu ((hF.comp measurable_fst).sub hh) hj
    refine (after_query hq (branch hc h1 h2)).congr ?_
    intro t O
    dsimp only [q,a,b,Function.comp_apply]
    rw [loop]
    dsimp only
    split <;> rfl

theorem plain_adaptive {o : T → V d} (ho : Measurable o) (D L δ : ℝ) :
    SmoothFamily d (fun t O => plain O (o t) D L δ) := by
  dsimp only [plain,basic]
  split
  · rename_i h
    let P : T × Reply d → Data (d ⊕ Unit) Empty :=
      fun _ => start h.1 h.2.1 h.2.2.1
    have hP : Data.Observable P := Data.Observable.const _
    have hq : Measurable (fun s : T × Reply d => o s.1) := ho.comp measurable_fst
    refine (after_query ho (loop_adaptive hq hq measurable_snd.fst hP L
      (budget (Fintype.card d) (D*Real.sqrt (L/δ))))).congr ?_
    intro t O
    dsimp only
    rw [count]
  · exact Adaptive.done o ho

theorem strong_adaptive {o : T → V d} (ho : Measurable o) (D L μ δ : ℝ) :
    SmoothFamily d (fun t O => strong O (o t) D L μ δ) := by
  dsimp only [strong]
  split
  · exact acceleration_adaptive ho _ _ _ _
  · exact plain_adaptive ho _ _ _

end Feasibility.Free.Lift
