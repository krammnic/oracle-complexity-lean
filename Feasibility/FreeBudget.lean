import Feasibility.FreeSearch

/-! # The finite search cannot reject an entire comparison ball -/
noncomputable section
namespace Feasibility.Free
open Determinant Endpoint Edits Matrix Reductions Profile
open scoped Matrix RealInnerProductSpace
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
  {l D r : ℝ} {Y : Type*}

def admissible (P : Data d ι) (l r : ℝ) (u : V d) :=
  P.l = (fun _ => l) ∧ P.h (⇑u) = 1 ∧ P.U = 1 ∧ P.A = 0 ∧
  (∀ i, ‖unpack (P.M i)‖ = 1) ∧ (∀ i, P.ρ i + r ≤ P.s (⇑u) i)

theorem final_bound (P : Data d ι) (u : V d)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r)
    (hl : l = C/(D^2/(Fintype.card d:ℝ)+r^2))
    (hu : ‖u‖ ≤ D) (hc : admissible P l r u)
    (hb : P.live (gain*Fintype.card ι)) :
    (Fintype.card ι:ℝ) < 100*C/gain*(1+cost (Fintype.card d) (D^2/r^2)) := by
  obtain ⟨hl',hh,hU,hA,ha,hs⟩ := hc
  have hp : 0 < C := by norm_num [C]
  have hL : 0 < l := by rw [hl]; positivity
  let a := fun i => unpack (P.M i)
  let t := P.s (⇑u)
  have he : slackRows P.M t = rows t a := rfl
  have h1 := hb.2 (⇑u) ⟨fun i => (add_pos (P.hρ i) hr).trans_le (hs i),by rw [hh]; norm_num⟩
  have h2 := P.for_comparison (⇑u) (fun i => (le_add_of_nonneg_right hr.le).trans (hs i))
  have hz : cap 1 0 1 = 0 := by norm_num [cap]
  rw [hl',hh,hU,hA,hz,add_zero,ridge_const,he,volume,det_diagonal,Finset.prod_const,
    Finset.card_univ] at h2
  have hw : 0 ≤ ∑ i, ‖a i‖^2 / (t i ^ 2 * l) :=
    Finset.sum_nonneg fun i _ => by positivity
  have htr := trace_cost t a hr hL ha (fun i =>
    (le_add_of_nonneg_left (P.hρ i).le).trans (hs i))
  have hlog := (separation_bound t a hn hL).trans
    (log_cost hn hr hp hl (by positivity) le_rfl hw htr)
  have hrad := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hL.le).trans
    (ridge_cost hn hr hp.le hl)
  apply cutoff hn hr Cpos gain_eq
  linarith only [h1,h2,hlog,hrad]

theorem search_bound (F : V d → V d × Y) (o u : V d) (k : ℕ) (P : Data d ι)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r)
    (hl : l = C/(D^2/(Fintype.card d:ℝ)+r^2))
    (hu : ‖u-o‖ ≤ D) (hc : admissible P l r (u-o))
    (hb : P.live (gain*Fintype.card ι))
    (hbad : ∀ a ∈ search F o k P, ‖(F a.1).1‖ = 1 ∧ r ≤ ⟪(F a.1).1,u-a.1⟫) :
    (Fintype.card ι:ℝ) + k < 100*C/gain*(1+cost (Fintype.card d) (D^2/r^2)) := by
  induction k generalizing ι with
  | zero => simpa using final_bound P _ hn hr hl hu hc hb
  | succ k ih =>
    let q := o + unpack P.pick
    let a := (F q).1
    rw [search] at hbad
    obtain ⟨hunit,hm⟩ := hbad (q,(F q).2) List.mem_cons_self
    change ‖a‖ = 1 at hunit
    change r ≤ ⟪a,u-q⟫ at hm
    have hne : (⇑a) ≠ 0 := by
      intro he
      have hh : a = 0 := by ext i; exact congrFun he i
      rw [hh,norm_zero] at hunit
      exact zero_ne_one hunit
    let P' := P.insert P.pick (⇑a) hne
    have hb' : P'.live (gain * Fintype.card (ι ⊕ Unit)) := by
      rw [Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      exact P.advanced hb _ hne
    have hc' : admissible P' l r (u-o) := by
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hc
      refine ⟨h1,h2,h3,h4,?_,?_⟩
      · rintro (i|i)
        · exact h5 i
        · exact hunit
      · unfold P'
        rw [P.inserted_slack]
        rintro (i|i)
        · exact h6 i
        · change P.width P.pick (⇑a) + r ≤ P.width P.pick (⇑a) +
            (⇑a) ⬝ᵥ ((⇑(u-o)) - P.pick)
          rw [dot,show unpack ((⇑(u-o)) - P.pick) = u-q by
            unfold q
            rw [← sub_sub]; rfl]
          exact add_le_add_left hm _
    have htail : ∀ t ∈ search F o k P', ‖(F t.1).1‖ = 1 ∧ r ≤ ⟪(F t.1).1,u-t.1⟫ := by
      intro t ht
      apply hbad
      apply List.mem_cons_of_mem
      rw [dif_neg hne]
      exact ht
    have he := ih P' hc' hb' htail
    rw [Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one] at he
    rw [Nat.cast_succ]; linarith only [he]

def logSearch (F : V d → V d × Y) (o : V d) (D r : ℝ) : List (V d × Y) :=
  let n := (Fintype.card d : ℝ)
  let l := C/(D^2/n+r^2)
  if h : 0 < l then search F o (budget n (D^2/r^2)) (init l h) else []

theorem search_spec (F : V d → V d × Y) (o : V d) (D : ℝ)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r) :
    let L := logSearch F o D r
    L.length ≤ budget (Fintype.card d) (D^2/r^2) ∧
    ∀ u, ‖u-o‖ ≤ D → ¬ ∀ a ∈ L, ‖(F a.1).1‖ = 1 ∧ r ≤ ⟪(F a.1).1,u-a.1⟫ := by
  let n := (Fintype.card d:ℝ)
  let l := C/(D^2/n+r^2)
  have hl : 0 < l := by unfold l C; positivity
  unfold logSearch
  dsimp only
  rw [dif_pos hl]
  refine ⟨length _ _ _ _,?_⟩
  intro u hu hbad
  have hc : admissible (init l hl) l r (u-o) :=
    ⟨rfl,by simp [Data.h,init,empty],rfl,rfl,fun i => i.elim,fun i => i.elim⟩
  have hb : (init (d:=d) l hl).live (gain*Fintype.card Empty) := by
    simpa using init_live (d:=d) hl
  have he := search_bound F o u _ _ hn hr rfl hu hc hb hbad
  simp only [Fintype.card_eq_zero,Nat.cast_zero,zero_add] at he
  exact not_lt_of_ge (budget_ge _ _) he

end Feasibility.Free
