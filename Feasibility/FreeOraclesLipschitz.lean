import Feasibility.FreeOracles
import Feasibility.Inexact
import Mathlib.Data.List.MinMax

/-! # Lipschitz minimization by searching a comparison ball

Queries outside the domain use only the Euclidean norm. Inside, a single
reply supplies both the value and the cut. The solver minimizes the saved
values over the filtered list, and reports the number of objective calls.
-/
noncomputable section
namespace Feasibility.Free
open Reductions Profile
open scoped RealInnerProductSpace
variable {d : Type} [Fintype d] [DecidableEq d] {D r G δ B τ η : ℝ}
    {y o z : V d} {f : V d → ℝ} {F : V d → ℝ × V d}

def approximate (f : V d → ℝ) (D τ η : ℝ) (F : V d → ℝ × V d) : Prop :=
  ∀ q, ‖q‖ ≤ D → |(F q).1 - f q| ≤ η ∧ Inexact.Approx f D τ q (F q).2

def exactOracle (f : V d → ℝ) (D : ℝ) (F : V d → ℝ × V d) : Prop :=
  ∀ q, ‖q‖ ≤ D → (F q).1 = f q ∧ Supports f D q (F q).2

omit [DecidableEq d] in
theorem exactOracle.approx (hF : exactOracle f D F) : approximate f D 0 0 F := by
  intro q hq
  obtain ⟨he,hg⟩ := hF q hq
  exact ⟨by simp [he],fun v hv => by rw [sub_zero]; exact hg v hv⟩

def assess (F : V d → ℝ × V d) (D : ℝ) (q : V d) : V d × Option ℝ :=
  if ‖q‖ ≤ D then
    let a := F q
    (inward a.2, some a.1)
  else (inward q, none)

def records (F : V d → ℝ × V d) (D : ℝ) (o : V d) (B r : ℝ) : List (V d × ℝ) :=
  (logSearch (assess F D) o B r).filterMap (fun p => p.2.map (Prod.mk p.1))

def best (L : List (V d × ℝ)) : V d :=
  ((L.argmin Prod.snd).getD (0,0)).1

def minimize (F : V d → ℝ × V d) (D : ℝ) (o : V d) (B r : ℝ) : V d × ℕ :=
  let L := records F D o B r
  (best L,L.length)

omit [Fintype d] [DecidableEq d] in
theorem best_spec {L : List (V d × ℝ)} {q : V d} {v : ℝ} (h : (q,v) ∈ L) :
    ∃ b, (best L,b) ∈ L ∧ b ≤ v := by
  unfold best
  cases he : L.argmin Prod.snd with
  | none => rw [List.argmin_eq_none.mp he] at h; contradiction
  | some a =>
    have ha : a ∈ L.argmin Prod.snd := he
    exact ⟨a.2,List.argmin_mem ha,List.le_of_mem_argmin h ha⟩

theorem records_spec (F : V d → ℝ × V d) (D : ℝ) (o : V d) (B r : ℝ)
    (q : V d) (v : ℝ) : (q,v) ∈ records F D o B r →
    ‖q‖ ≤ D ∧ v = (F q).1 := by
  intro h
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp h
  rw [label _ _ _ _ _ ha] at he
  by_cases hh : ‖a.1‖ ≤ D
  · simp only [assess,if_pos hh] at he
    change some (a.1,(F a.1).1) = some (q,v) at he
    rw [Option.some.injEq,Prod.mk.injEq] at he
    rw [← he.1, ← he.2]
    exact ⟨hh,rfl⟩
  · simp [assess,hh] at he

theorem records_count (F : V d → ℝ × V d) (D : ℝ) (o : V d) (B : ℝ)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r) :
    ((records F D o B r).length : ℝ) ≤
      (100*C/gain+1)*(1+cost (Fintype.card d) (B^2/r^2)) := by
  refine le_trans ?_ (log_count (assess F D) o B hn hr)
  exact Nat.cast_le.mpr (List.length_filterMap_le _ _)

/-- If no recorded objective value comes from an accurate point, every
search step is a unit cut with the required margin. -/
theorem accurate_record (hF : approximate f D τ η F)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r)
    (hball : ∀ u, ‖u-z‖ ≤ r → ‖u‖ ≤ D ∧ f u - f y ≤ δ)
    (hz : ‖z-o‖ ≤ B) :
    ∃ q v, (q,v) ∈ records F D o B r ∧ f q - f y ≤ δ+τ := by
  by_contra! hbad
  apply (search_spec (assess F D) o B hn hr).2 z hz
  intro a ha
  have hrow : Inexact.Row f D τ a.1 (assess F D a.1).1 := by
    by_cases h : ‖a.1‖ ≤ D
    · exact Or.inr ⟨h,_,(hF a.1 h).2,by simp [assess,h]⟩
    · exact Or.inl ⟨lt_of_not_ge h,by simp [assess,h]⟩
  have hb (h : ‖a.1‖ ≤ D) : δ+τ < f a.1 - f y := by
    apply hbad a.1 (F a.1).1
    apply List.mem_filterMap.mpr
    refine ⟨a,ha,?_⟩
    rw [label _ _ _ _ _ ha]
    simp [assess,h]
  have hp (u : V d) (hu : ‖u-z‖ ≤ r) :=
    Inexact.preserves hrow hb (hball u hu).1 (hball u hu).2
  have hunit := (hp z (by rw [sub_self,norm_zero]; exact hr.le)).1
  exact ⟨hunit,ball_margin hr.le hunit (fun u hu => (hp u hu).2)⟩

theorem minimize_ball (hF : approximate f D τ η F)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r)
    (hball : ∀ u, ‖u-z‖ ≤ r → ‖u‖ ≤ D ∧ f u - f y ≤ δ)
    (hz : ‖z-o‖ ≤ B) :
    let p := minimize F D o B r
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ+τ+2*η ∧
      (p.2 : ℝ) ≤ (100*C/gain+1)*(1+cost (Fintype.card d) (B^2/r^2)) := by
  obtain ⟨q,v,hm,hq⟩ := accurate_record hF hn hr hball hz
  obtain ⟨b,hb,hle⟩ := best_spec hm
  obtain ⟨h₁,e₁⟩ := records_spec _ _ _ _ _ _ _ hm
  obtain ⟨h₂,e₂⟩ := records_spec _ _ _ _ _ _ _ hb
  rw [e₁,e₂] at hle
  exact ⟨h₂,Inexact.selection (hF _ h₂).1 (hF _ h₁).1 hle hq,records_count F D o B hn hr⟩

end Feasibility.Free
