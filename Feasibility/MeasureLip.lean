import Feasibility.MeasureLipRecords
import Feasibility.MeasureLog

/-! # Measurable strategies for separation and Lipschitz minimization

All maps act on the complete reply history. A query outside the domain
uses only the query point, costs zero, and obtains no reply. A restart
may be centered at the winner of any preceding search. -/
noncomputable section
namespace Feasibility.Free
open FreeLipschitz
variable {d T : Type} [Fintype d] [MeasurableSpace T]

omit [Fintype d] in
theorem reply_adaptive :
    Adaptive (fun _ : V d => True)
      (fun q (O : V d → Option (V d)) => (reply O q, 1)) := by
  let g : Option (V d) → V d × Bool := fun a => match a with
    | none => (0,true)
    | some v => (v,false)
  have hg : Measurable g := measurable_cases (measurable_id.prodMk measurable_const)
  exact Adaptive.one id measurable_id (fun _ => trivial) (fun _ => g) (hg.comp measurable_snd)

theorem assess_adaptive (D : ℝ) :
    Adaptive (fun q : V d => ‖q‖ ≤ D)
      (fun q (F : V d → ℝ × V d) =>
        (assess F D q, if (assess F D q).2.isSome then 1 else 0)) := by
  apply Adaptive.split (fun q => ‖q‖ ≤ D)
    (measurableSet_le measurable_id.norm measurable_const)
  · refine Adaptive.congr (Adaptive.one Subtype.val measurable_subtype_coe
      (fun q => q.property) (fun _ (a : ℝ × V d) => (Reductions.inward a.2, some a.1))
      ((measurable_inward measurable_snd.snd).prodMk (measurable_some measurable_snd.fst))) ?_
    intro q F
    simp [assess, q.property]
  · refine Adaptive.congr (Adaptive.done
      (fun q => (Reductions.inward q.val, (none : Option ℝ)))
      ((measurable_inward measurable_subtype_coe).prodMk measurable_const)) ?_
    intro q F
    simp [assess, q.property]

variable [DecidableEq d]

theorem separation_family {o : T → V d} (ho : Measurable o) (D r : ℝ) :
    Adaptive (fun _ : V d => True) (fun t O => decideBall O (o t) D r) := by
  have hh := log_adaptive (step := reply (d := d)) (paid := fun _ => true)
    reply_adaptive o ho D r
  have hb := hh.map (fun _ L => (L.find? Prod.snd).map Prod.fst)
    (measurable_inside.comp measurable_snd)
  simpa only [audit,List.countP_true,decideBall] using hb

theorem separation_adaptive (o : V d) (D r : ℝ) :
    Adaptive (fun _ : V d => True) (fun (_ : Unit) O => decideBall O o D r) :=
  separation_family measurable_const D r

theorem minimize_adaptive (D : ℝ) {o : T → V d} (ho : Measurable o) (B r : ℝ) :
    Adaptive (fun q => ‖q‖ ≤ D) (fun t F => minimize F D (o t) B r) := by
  have hh := log_adaptive (step := fun F => assess F D) (paid := Option.isSome)
    (assess_adaptive D) o ho B r
  have hb := hh.map (fun _ L => best (L.filterMap (fun p => p.2.map (Prod.mk p.1))))
    (measurable_saved.comp measurable_snd)
  have he (a : V d × Option ℝ) : (a.2.map (Prod.mk a.1)).isSome = a.2.isSome := by
    cases a.2 <;> rfl
  simp only [minimize, records, List.length_filterMap_eq_countP, he]
  exact hb

theorem ordinary_adaptive (D G δ : ℝ) :
    Adaptive (fun q : V d => ‖q‖ ≤ D) (fun (_ : Unit) F => ordinary F D G δ) := by
  unfold ordinary
  split
  · exact Adaptive.done _ measurable_const
  · exact minimize_adaptive D measurable_const _ _

theorem solve_adaptive (D G : ℝ) {o : T → V d} (ho : Measurable o) (B e : ℝ) :
    Adaptive (fun q => ‖q‖ ≤ D) (fun t F => solve F D G (o t) B e) := by
  unfold solve
  split
  · exact Adaptive.done _ measurable_const
  · exact minimize_adaptive D ho _ _

theorem phases_adaptive (D G μ : ℝ) (k : ℕ) (e : ℝ) :
    Adaptive (fun q : V d => ‖q‖ ≤ D)
      (fun (_ : Unit) F => phases (solve F D G) μ k e) := by
  induction k generalizing e with
  | zero =>
    simp only [phases]
    exact solve_adaptive D G measurable_const _ _
  | succ k ih =>
    simp only [phases]
    exact (ih (2*e)).bind (fun _ o F => solve F D G o (Real.sqrt (4*e/μ)) e)
      (solve_adaptive D G measurable_snd _ _)

theorem warm_adaptive (D G μ E : ℝ) :
    Adaptive (fun q : V d => ‖q‖ ≤ D)
      (fun (_ : Unit) F => warm (solve F D G) D μ E) := by
  unfold warm
  split
  · exact phases_adaptive _ _ _ _ _
  · exact Adaptive.done _ measurable_const

theorem strong_adaptive (D G μ δ : ℝ) :
    Adaptive (fun q : V d => ‖q‖ ≤ D) (fun (_ : Unit) F =>
      runCount (solve F D G) (Fintype.card d) D G μ δ) := by
  unfold runCount
  split
  · exact solve_adaptive D G measurable_const _ _
  split
  · exact warm_adaptive _ _ _ _
  let E := G^2/(μ*(Fintype.card d : ℝ))
  exact (warm_adaptive D G μ E).bind
    (fun _ o F => solve F D G o (Real.sqrt (2*E/μ)) δ)
    (solve_adaptive D G measurable_snd _ _)

end Feasibility.Free
