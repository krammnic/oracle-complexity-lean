import Feasibility.Adaptive
import Feasibility.MeasureData
import Feasibility.FreeOraclesAudit
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Measurability of the full search transcript with its paid call count -/
noncomputable section
namespace Feasibility.Free
variable {d ι A Y T : Type} [Fintype d] [DecidableEq d] [Fintype ι]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace T]
    {allowed : V d → Prop} {step : (V d → A) → V d → V d × Y} {paid : Y → Bool}

open Classical in
theorem search_adaptive
    (hs : Adaptive allowed (fun q F => (step F q, if paid (step F q).2 then 1 else 0)))
    (o : T → V d) (ho : Measurable o) (k : ℕ) {P : T → Data d ι} (hP : Data.Observable P) :
    Adaptive allowed (fun t F => audit paid (search (step F) (o t) k (P t))) := by
  induction k generalizing T ι with
  | zero =>
    simp only [search]
    exact Adaptive.done (fun _ => []) measurable_const
  | succ k ih =>
    let q := fun t => o t + unpack (P t).pick
    have hq : Measurable q :=
      ho.add ((EuclideanSpace.equiv d ℝ).symm.continuous.measurable.comp hP.pick)
    let cut := fun z : T × V d × Y => ⇑z.2.1
    have hm : Measurable cut :=
      (EuclideanSpace.equiv d ℝ).continuous.measurable.comp measurable_snd.fst
    let tail := fun (z : T × V d × Y) (F : V d → A) =>
      if h : cut z = 0 then []
      else search (step F) (o z.1) k ((P z.1).insert (P z.1).pick (cut z) h)
    have ht : Adaptive allowed (fun z F => audit paid (tail z F)) := by
      apply Adaptive.split (fun z => cut z = 0) (hm (measurableSet_singleton 0))
      · refine (Adaptive.done (fun _ => []) measurable_const).congr ?_
        intro z F
        simp only [tail,dif_pos z.property]
        rfl
      · have ho' := ho.comp (measurable_subtype_coe (p := fun z => ¬ cut z = 0)).fst
        have hp' := hP.comp (measurable_subtype_coe (p := fun z => ¬ cut z = 0)).fst
        have hh := hp'.insert _ _ hp'.pick (hm.comp measurable_subtype_coe) (fun z => z.property)
        refine (ih _ ho' hh).congr ?_
        intro z F
        simp only [tail,dif_neg z.property]
        rfl
    have hm' := ht.map (fun z L => (q z.1,z.2.2) :: L)
      (measurable_cons ((hq.comp measurable_fst.fst).prodMk measurable_fst.snd.snd) measurable_snd)
    have hb := (hs.comp hq).bind
      (fun t a F => ((q t,a.2) :: tail (t,a) F,(audit paid (tail (t,a) F)).2)) hm'
    simp only [search,audit,List.countP_cons]
    simpa only [audit,Nat.add_comm (if _ then 1 else 0)] using hb

theorem log_adaptive
    (hs : Adaptive allowed (fun q F => (step F q, if paid (step F q).2 then 1 else 0)))
    (o : T → V d) (ho : Measurable o) (D r : ℝ) :
    Adaptive allowed (fun t F => audit paid (logSearch (step F) (o t) D r)) := by
  unfold logSearch
  dsimp only
  split
  · exact search_adaptive hs o ho _ (Data.Observable.const _)
  · exact Adaptive.done (fun _ => []) measurable_const

end Feasibility.Free
