import Feasibility.MeasureLipTypes
import Feasibility.FreeOraclesAudit
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Measurability of finite-transcript postprocessing

We use the exact tie-breaking rule of `List.argmin` and the actual
`filterMap` used for domain-only steps. No regularity is assumed of an
oracle as a function of its query point. -/
noncomputable section
namespace Feasibility.Free

variable {α β T : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace T]
  {d : Type}

theorem measurable_filterMap [Inhabited α] [Inhabited β]
    {f : α → Option β} (hf : Measurable f) :
    Measurable (fun l : List α => l.filterMap f) := by
  apply measurable_fold _ (fun a l =>
    Option.casesOn (motive := fun _ => List β) (f a) l (fun b => b :: l))
  · exact measurable_option (hf.comp measurable_fst) measurable_snd
      (g := fun p b => b :: p.2)
      (measurable_cons measurable_snd measurable_fst.snd)
  · intro a l
    rw [List.filterMap_cons]
    cases f a <;> rfl

theorem measurable_argmin [Inhabited α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun l : List α => l.argmin f) := by
  apply measurable_fold _ (fun a v =>
    Option.casesOn (motive := fun _ => Option α) v (some a)
      (fun c => if f c < f a then some c else some a))
  · apply measurable_option (x := Prod.snd) measurable_snd (measurable_some measurable_fst)
      (g := fun p c => if f c < f p.1 then some c else some p.1)
    exact Measurable.ite
      (measurableSet_lt (hf.comp measurable_snd) (hf.comp measurable_fst.fst))
      (measurable_some measurable_snd) (measurable_some measurable_fst.fst)
  · exact fun a l => List.argmin_cons _ a l

theorem measurable_find [Inhabited α] {f : α → Bool} (hf : Measurable f) :
    Measurable (fun l : List α => l.find? f) := by
  apply measurable_fold _ (fun a v => if f a then some a else v)
  · exact Measurable.ite ((hf.comp measurable_fst) (measurableSet_singleton true))
      (measurable_some measurable_fst) measurable_snd
  · intro a l
    rw [List.find?_cons]
    cases f a <;> rfl

theorem measurable_best : Measurable (best (d := d)) :=
  (measurable_getD (measurable_argmin measurable_snd) (0,0)).fst

theorem measurable_saved : Measurable (fun l : List (V d × Option ℝ) =>
    best (l.filterMap (fun p => p.2.map (Prod.mk p.1)))) := by
  apply measurable_best.comp
  apply measurable_filterMap
  have he : (fun p : V d × Option ℝ => p.2.map (Prod.mk p.1)) =
      (fun p => Option.casesOn (motive := fun _ => Option (V d × ℝ))
        p.2 none (fun a => some (p.1,a))) := by
    funext p
    cases p.2 <;> rfl
  rw [he]
  exact measurable_option measurable_snd measurable_const
    (g := fun p a => some (p.1,a)) (measurable_some (measurable_fst.fst.prodMk measurable_snd))

theorem measurable_inside : Measurable (fun l : List (V d × Bool) =>
    (l.find? Prod.snd).map Prod.fst) :=
  (measurable_cases (f := fun z : Option (V d × Bool) => z.map Prod.fst)
    (measurable_some measurable_fst)).comp (measurable_find measurable_snd)

theorem measurable_inward [Fintype d] {v : T → V d} (hv : Measurable v) :
    Measurable (fun t => Reductions.inward (v t)) :=
  (hv.norm.inv.smul hv).neg

end Feasibility.Free
