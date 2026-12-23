import Feasibility.FreeOraclesAccess
import Feasibility.FreeOraclesFinal

/-! # Exact query access for the unrestricted searches

The decision-tree proofs share neither the problem assumptions nor the
correctness proofs. They hold for every fixed oracle, including invalid
ones. An outside-domain step is a deterministic calculation at zero cost.
-/
noncomputable section
namespace Feasibility.Free
open FreeLipschitz
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
    {A Y : Type} {allowed : V d → Prop}

section Generic

def audit (paid : Y → Bool) (L : List (V d × Y)) : List (V d × Y) × ℕ :=
  (L,L.countP (fun a => paid a.2))

variable {step : (V d → A) → V d → V d × Y} {paid : Y → Bool}

open Classical in
theorem search_access
    (hs : ∀ q, Access allowed (fun F => (step F q, if paid (step F q).2 then 1 else 0)))
    (o : V d) (k : ℕ) (P : Data d ι) :
    Access allowed (fun F => audit paid (search (step F) o k P)) := by
  induction k generalizing ι with
  | zero =>
    simp only [search]
    exact Access.done []
  | succ k ih =>
    let q := o + unpack P.pick
    let tail := fun (a : V d × Y) (F : V d → A) =>
      if h : (⇑a.1) = 0 then []
      else search (step F) o k (P.insert P.pick (⇑a.1) h)
    have ht (a : V d × Y) : Access allowed (fun F => audit paid (tail a F)) := by
      unfold tail
      by_cases h : (⇑a.1) = 0
      · simp only [dif_pos h]
        exact Access.done []
      · simp only [dif_neg h]
        exact ih _
    have hb := (hs q).bind
      (f := fun a F => ((q,a.2) :: tail a F, (audit paid (tail a F)).2))
      (fun a => (ht a).map (fun L => (q,a.2) :: L))
    simp only [search,audit,List.countP_cons]
    simpa only [audit,Nat.add_comm (if _ then 1 else 0)] using hb

theorem log_access
    (hs : ∀ q, Access allowed (fun F => (step F q, if paid (step F q).2 then 1 else 0)))
    (o : V d) (D r : ℝ) :
    Access allowed (fun F => audit paid (logSearch (step F) o D r)) := by
  unfold logSearch
  dsimp only
  split
  · exact search_access hs _ _ _
  · exact Access.done []

end Generic

theorem separation_access (o : V d) (D r : ℝ) :
    Access (fun _ => True) (fun O => decideBall O o D r) := by
  have hh := log_access (step := reply (d:=d)) (paid := fun _ => true)
    (allowed := fun _ => True)
    (fun q => Access.one (allowed:=fun _ : V d => True) q trivial (fun a : Option (V d) => match a with
      | none => (0,true)
      | some v => (v,false))) o D r
  have hb := hh.map (fun L => (L.find? Prod.snd).map Prod.fst)
  simpa only [audit,List.countP_true,decideBall] using hb

theorem minimize_access (D : ℝ) (o : V d) (B r : ℝ) :
    Access (fun q => ‖q‖ ≤ D) (fun F => minimize F D o B r) := by
  have hs (q : V d) : Access (fun u => ‖u‖ ≤ D) (fun F : V d → ℝ × V d =>
      (assess F D q, if (assess F D q).2.isSome then 1 else 0)) := by
    by_cases h : ‖q‖ ≤ D
    · simp only [assess,if_pos h,Option.isSome_some,if_true]
      exact Access.one (allowed := fun u : V d => ‖u‖ ≤ D) q h (fun a : ℝ × V d => (Reductions.inward a.2,some a.1))
    · simp only [assess,if_neg h,Option.isSome_none,Bool.false_eq_true,if_false]
      exact Access.done _
  have hh := log_access (step := fun F => assess F D) (paid := Option.isSome) hs o B r
  have hb := hh.map (fun L => best (L.filterMap (fun p => p.2.map (Prod.mk p.1))))
  have he (a : V d × Option ℝ) : (a.2.map (Prod.mk a.1)).isSome = a.2.isSome := by
    cases a.2 <;> rfl
  simp only [minimize, records, List.length_filterMap_eq_countP, he]
  exact hb

theorem ordinary_access (D G δ : ℝ) :
    Access (fun q : V d => ‖q‖ ≤ D) (fun F => ordinary F D G δ) := by
  unfold ordinary
  split
  · exact Access.done _
  · exact minimize_access _ _ _ _

theorem solve_access (D G : ℝ) (o : V d) (B e : ℝ) :
    Access (fun q => ‖q‖ ≤ D) (fun F => solve F D G o B e) := by
  unfold solve
  split
  · exact Access.done _
  · exact minimize_access _ _ _ _

theorem phases_access (D G μ : ℝ) (k : ℕ) (e : ℝ) :
    Access (fun q : V d => ‖q‖ ≤ D) (fun F => phases (solve F D G) μ k e) := by
  induction k generalizing e with
  | zero => simp only [phases]; exact solve_access _ _ _ _ _
  | succ k ih =>
    simp only [phases]
    exact (ih (2*e)).bind (f := fun o F => solve F D G o (Real.sqrt (4*e/μ)) e)
      (fun o => solve_access _ _ _ _ _)

theorem warm_access (D G μ E : ℝ) :
    Access (fun q : V d => ‖q‖ ≤ D) (fun F => warm (solve F D G) D μ E) := by
  unfold warm
  split
  · exact phases_access _ _ _ _ _
  · exact Access.done _

theorem strong_access (D G μ δ : ℝ) :
    Access (fun q : V d => ‖q‖ ≤ D) (fun F =>
      runCount (solve F D G) (Fintype.card d) D G μ δ) := by
  unfold runCount
  split
  · exact solve_access _ _ _ _ _
  split
  · exact warm_access _ _ _ _
  let E := G^2/(μ*(Fintype.card d : ℝ))
  exact (warm_access D G μ E).bind
    (f := fun o F => solve F D G o (Real.sqrt (2*E/μ)) δ)
    (fun o => solve_access _ _ _ _ _)

end Feasibility.Free
