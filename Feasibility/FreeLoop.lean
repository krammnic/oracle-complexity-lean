import Feasibility.FreeLift
import Feasibility.FreeStart

/-! # An oracle program on the lifted state
One evaluation of the pair O is made at each nonterminal step.
The output is the final feasible candidate, accompanied by the trace. -/
noncomputable section
namespace Feasibility.Free.Lift
open Determinant Endpoint Edits Matrix Reductions Profile
open scoped Matrix RealInnerProductSpace
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {l U A E F L δ D K n : ℝ}

def theta (P : Data (d⊕Unit) ι) := P.h P.pick/(P.h P.pick+P.A)
def point (o y : V d) (P : Data (d⊕Unit) ι) :=
  (1-theta P) • y + theta P • spatial o P.pick
def update (y q g : V d) (L t : ℝ) := (1-t) • y + t • (q - L⁻¹ • g)

def loop (O : V d → ℝ × V d) (o : V d) (L : ℝ) : ℕ → {ι : Type} → [Fintype ι] →
    Data (d⊕Unit) ι → V d → ℝ → V d × List (V d)
  | 0, _, _, _, y, _ => (y,[])
  | k+1, _, _, P, y, F =>
    let q := point o y P
    let r := O q
    let t := F-r.1+‖r.2‖^2/(2*L)
    let p := if t < theta P * P.h P.pick / 2 then
      loop O o L k (P.insert P.pick (dir r.2) (nonzero r.2)) y F
    else
      loop O o L k (P.decrease P.pick) (update y q r.2 L (step P / t)) (F-step P)
    (p.1, q :: p.2)

theorem count (O : V d → ℝ × V d) (o : V d) (k : ℕ)
    (P : Data (d⊕Unit) ι) (y : V d) (F : ℝ) :
    (loop O o L k P y F).2.length = k := by
  induction k generalizing ι y F with
  | zero => rfl
  | succ k ih =>
    rw [loop,List.length_cons]
    split <;> rw [ih]

def oracle (f : V d → ℝ) (G : V d → V d) (x : V d) := (f x,G x)

variable {f : V d → ℝ} {G : V d → V d}
theorem accurate (o x : V d)
    (hd : n = Fintype.card d) (hδ : 0 < δ) (hL : 0 < L)
    (hn1 : 1 ≤ n) (hK : 0 < K)
    (hU : U = L*D^2) (hK2 : K^2 = U/δ) (hA : A = (n*K/(n+K))*δ)
    (hl : l = C / (D^2/n + A/L))
    (hq : (l * ‖o-x‖^2 + (f x+δ/2-E)^2 / U^2)/2 ≤ l * D^2/2 + 2)
    (hc : ConvexOn ℝ Set.univ f)
    (hsup : ∀ q b, f q + ⟪G q,b-q⟫ ≤ f b)
    (hupper : ∀ q a, f (q+a) ≤ f q + ⟪G q,a⟫ + L / 2 * ‖a‖^2)
    (k j : ℕ) (P : Data (d⊕Unit) ι) (y : V d) (F : ℝ)
    (hk : j+k = budget n K) (hj : Fintype.card ι ≤ j)
    (hb : P.live (gain*j))
    (hs : Shape P (target o x (f x+δ/2-E)) l U A E F L δ)
    (hy : f y ≤ F) :
    f (loop (oracle f G) o L k P y F).1 - f x ≤ δ := by
  induction k generalizing ι j y F with
  | zero =>
    rw [Nat.add_zero] at hk
    subst j
    have hu := ceiling o x (f x) hs hd hδ hL hn1 hK hj hU hK2 hA hl hq hb
    change f y - f x ≤ δ
    linarith
  | succ k ih =>
    let q := point o y P
    have hx := P.picked hb
    have hh := hx.1.2
    have ha := P.hA
    have he : gain*((j+1:ℕ):ℝ) = gain*j + gain := by push_cast; ring
    rw [loop]
    dsimp only [oracle]
    split
    · rename_i hcut
      refine ih (j+1) _ y F (by omega) ?_ ?_ (hs.more (G q) ?_) hy
      · rw [Fintype.card_sum,Fintype.card_unit]; omega
      · rw [he]; exact P.advanced hb _ _
      · rw [distance,← hs.2.2.1]
        exact Smooth.insertion_margin hL hh ha (show theta P = _ from rfl)
          (hs.2.2.2.1 P.pick) (show q = (1-theta P) • y + theta P • spatial o P.pick from rfl)
          hy (hsup q) hcut
    · rename_i hcap
      refine ih (j+1) _ _ _ (by omega) (by omega) ?_ hs.less ?_
      · rw [he]
        exact ⟨⟨_,P.decrease_ok _ hx.1⟩,fun z hz =>
          (add_le_add_right (hb.2 _ hx.1) _).trans (P.decrease_gain _ _ hx hz)⟩
      · have ht : 0 < theta P := by unfold theta; positivity
        exact (Smooth.cap_update hL (show (0:ℝ) < 1/8 by norm_num) (by norm_num) hh ht hc hy
          (hupper q) rfl (le_of_not_gt hcap)).2.2

end Feasibility.Free.Lift
