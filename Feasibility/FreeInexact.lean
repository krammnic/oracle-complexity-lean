import Feasibility.FreeGeneral
import Feasibility.FreeSmoothAccess

/-! # Variable-margin and inexact lifted search

We derive a uniform sufficient tolerance using the cap coordinate of
the metric. Alternatively the condition on the product of noise and cap ratio is tested only on
actual insertions before the goal is reached. The solver is the same
adaptive program as for exact first-order queries. Its input has no
minimizer or bound on the realized cap slacks.
-/
noncomputable section
namespace Feasibility.Free.Lift
open Determinant Endpoint Edits Matrix Reductions Profile
open scoped Matrix RealInnerProductSpace
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {l U A E F L δ D K n τ : ℝ} {f : V d → ℝ} {O : V d → ℝ × V d}

/-- A predicate on the actual run. Once the target cap is reached the
rest of the run no longer requires a condition on its cuts. -/
def safe (O : V d → ℝ × V d) (o : V d) (L δ τ b : ℝ) :
    ℕ → {ι : Type} → [Fintype ι] → Data (d⊕Unit) ι → V d → ℝ → Prop
  | 0, _, _, _, _, _ => True
  | k+1, _, _, P, y, F =>
    let q := point o y P
    let r := O q
    let t := F-r.1+‖r.2‖^2/(2*L)
    if t < theta P * P.h P.pick / 2 then
      (b+δ < F → P.A/P.h P.pick*τ ≤ δ/4) ∧
      safe O o L δ τ b k (P.insert P.pick (dir r.2) (nonzero r.2)) y F
    else
      safe O o L δ τ b k (P.decrease P.pick) (update y q r.2 L (step P / t)) (F-step P)

theorem exact_safe (O : V d → ℝ × V d) (o : V d) (L b : ℝ) (hδ : 0 < δ)
    (k : ℕ) (P : Data (d⊕Unit) ι) (y : V d) (F : ℝ) :
    safe O o L δ 0 b k P y F := by
  induction k generalizing ι y F with
  | zero => trivial
  | succ k ih =>
    rw [safe]
    split
    · exact ⟨fun _ => by rw [mul_zero]; positivity,ih _ _ _⟩
    · apply ih

theorem noisy (o x : V d)
    (hd : n = Fintype.card d) (hδ : 0 < δ) (hL : 0 < L)
    (hn1 : 1 ≤ n) (hK : 1 ≤ K)
    (hU : U = L*D^2) (hK2 : U = K^2*δ) (hA : 0 < A)
    (hl : l = C / (D^2/n + A/L))
    (hc : ConvexOn ℝ Set.univ f)
    (hr : ∀ q, Error.Reply f q (O q).2 (O q).1 L τ)
    (k j : ℕ) (P : Data (d⊕Unit) ι) (y : V d) (F : ℝ)
    (hq : f x+δ < F → (l * ‖o-x‖^2 + (f x+δ/2-E)^2 / U^2)/2 ≤ l * D^2/2 + 2)
    (hk : j+k = generalBudget n U A δ K) (hj : Fintype.card ι ≤ j)
    (hb : P.live (gain*j))
    (hs : f x + δ < F → Shape P (target o x (f x+δ/2-E)) l U A E F (2*L) (δ/2))
    (hy : f y ≤ F+τ) (hgood : safe O o L δ τ (f x) k P y F ∨
      τ ≤ δ^2/(8*A*ratioLimit (generalBudget n U A δ K))) :
    f (loop O o L k P y F).1 - f x ≤ δ+τ := by
  induction k generalizing ι j y F with
  | zero =>
    rw [Nat.add_zero] at hk
    subst j
    have hu : F ≤ f x+δ := by
      by_contra! h
      exact not_le_of_gt h (general_ceiling o x (f x) (hs h) hd hδ hL hn1 hK hj hU hK2 hA hl (hq h) hb)
    change f y - f x ≤ δ+τ
    linarith
  | succ k ih =>
    let q := point o y P
    have hx := P.picked hb
    have hh := hx.1.2
    have ha := P.hA
    have he : gain*((j+1:ℕ):ℝ) = gain*j + gain := by push_cast; ring
    rw [loop]
    rw [safe] at hgood
    dsimp only at hgood ⊢
    split
    · rename_i hcut
      rw [if_pos hcut] at hgood
      refine ih (j+1) _ y F hq (by omega) ?_ ?_ ?_ hy (hgood.imp_left And.right)
      · rw [Fintype.card_sum,Fintype.card_unit]; omega
      · rw [he]; exact P.advanced hb _ _
      · intro h
        have hsh := hs h
        apply hsh.more (O q).2
        rw [distance,← hsh.2.2.1,show δ/2/2=δ/4 by ring]
        exact Error.margin (hr q) hL hh ha (show theta P = _ from rfl)
          (hsh.2.2.2.1 P.pick) (show q = (1-theta P) • y + theta P • spatial o P.pick from rfl)
          hy hcut x (by
            rcases hgood with hsafe|ht
            · exact hsafe.1 h
            obtain ⟨hok,hvert,hcomp⟩ := general_compare o x (f x) hsh hd hδ hL hn1 hK
              (by omega) hU hK2 hA hl (hq h) h
            rw [hsh.2.2.1]
            exact small_error hδ hh hA (floor_cap hb hok hvert hcomp) ht)
    · rename_i hcap
      rw [if_neg hcap] at hgood
      refine ih (j+1) _ _ _ (fun h => hq (h.trans_le (sub_le_self _ (by unfold step; positivity)))) (by omega) (by omega) ?_ ?_ ?_ hgood
      · rw [he]
        exact ⟨⟨_,P.decrease_ok _ hx.1⟩,fun z hz =>
          (add_le_add_right (hb.2 _ hx.1) _).trans (P.decrease_gain _ _ hx hz)⟩
      · intro h
        exact (hs (h.trans_le (sub_le_self _ (by unfold step; positivity)))).less
      · have ht : 0 < theta P := by unfold theta; positivity
        exact (Error.cap hL (hr q) (show (0:ℝ) < 1/8 by norm_num) (by norm_num) hh ht hc hy
          rfl (le_of_not_gt hcap)).2.2

def variableRun (O : V d → ℝ × V d) (o : V d) (L δ K : ℝ)
    (hl : 0 < l) (hu : 0 < U) (ha : 0 < A) : V d × ℕ :=
  let p := loop O o L (generalBudget (Fintype.card d) U A δ K)
    (start hl hu ha.le) o (O o).1
  (p.1,p.2.length+1)

theorem variable_access (o : V d) (L δ K : ℝ)
    (hl : 0 < l) (hu : 0 < U) (ha : 0 < A) :
    Can d (fun O => variableRun O o L δ K hl hu ha) := by
  exact Access.ask (allowed:=fun _ => True) (A:=ℝ × V d) o trivial
    (fun r O => let s := loop O o L (generalBudget (Fintype.card d) U A δ K) (start hl hu ha.le) o r.1; (s.1,s.2.length))
    (fun _ => loop_access _ _ _ _ _ _)

theorem inexact_smooth (o x : V d) (hl : 0 < l) (hu : 0 < U) (ha : 0 < A)
    (hn : 1 ≤ (Fintype.card d:ℝ)) (hδ : 0 < δ) (hL : 0 < L)
    (hK : 1 ≤ K) (hU : U = L*D^2) (hK2 : U = K^2*δ) (hA : A ≤ U)
    (he : l = C / (D^2/(Fintype.card d:ℝ) + A/L))
    (hc : ConvexOn ℝ Set.univ f) (hr : ∀ q, Error.Reply f q (O q).2 (O q).1 L τ)
    (hD : ‖o-x‖ ≤ D) (hi : (O o).1 ≤ f x + U/2)
    (hgood : safe O o L δ τ (f x) (generalBudget (Fintype.card d) U A δ K)
      (start hl hu ha.le) o (O o).1 ∨
      τ ≤ δ^2/(8*A*ratioLimit (generalBudget (Fintype.card d) U A δ K))) :
    let p := variableRun O o L δ K hl hu ha
    f p.1 - f x ≤ δ+τ ∧ p.2 = generalBudget (Fintype.card d) U A δ K + 1 := by
  refine ⟨?_,by dsimp only [variableRun]; rw [count]⟩
  have ht := Error.initial (hr o)
  refine noisy (E:=(O o).1+A) o x rfl hδ hL hn hK hU hK2 ha he hc hr (generalBudget (Fintype.card d) U A δ K) 0
    (start hl hu ha.le) o (O o).1 ?_ (by simp) (by simp) ?_ ?_ (by linarith [ht.1]) hgood
  · have hd : δ ≤ U := by
      rw [hK2]; exact le_mul_of_one_le_left hδ.le (one_le_pow₀ hK)
    have hrad := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2) hl.le
    intro h
    have hq : |f x+δ/2-((O o).1+A)| ≤ 2*U := by rw [abs_le]; constructor <;> linarith
    have hh := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at hh
    have hv : (f x+δ/2-((O o).1+A))^2/U^2 ≤ 4 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith only [hv,hrad]
  · simpa only [Nat.cast_zero,mul_zero] using start_live (d:=d) hl hu ha.le
  · exact fun _ => ⟨rfl,rfl,rfl,fun p => by rw [start_h]; ring,fun i => i.elim⟩

end Feasibility.Free.Lift
