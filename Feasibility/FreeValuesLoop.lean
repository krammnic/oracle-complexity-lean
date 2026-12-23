import Feasibility.FreeSmooth
import Feasibility.FreeOraclesAccess
import Feasibility.ReductionsErrorValues

/-! # Exact value queries for the lifted smooth search

The trial value is queried explicitly. The spatial forward difference
step depends only on the current geometric data. We run the lifted
comparison with smoothness 2L, accuracy δ/2 and benchmark f(x)+δ/4.
-/
noncomputable section
namespace Feasibility.Free.Values
open Determinant Endpoint Edits Matrix Reductions Profile Lift
open scoped Matrix RealInnerProductSpace
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {l U A E F L δ D K n : ℝ}

def spacing (o y : V d) (P : Data (d⊕Unit) ι) (D L δ : ℝ) :=
  let q := point o y P
  let B := ‖spatial o P.pick-q‖ + ‖q-o‖ + D
  let ε := min (Real.sqrt (L*theta P*δ)/2) (δ/(8*B))
  2*ε/(L*Real.sqrt (Fintype.card d))

def trial (q g : V d) (L : ℝ) := q - (2*L)⁻¹ • g

def run (f : V d → ℝ) (o : V d) (D L δ : ℝ) : ℕ → {ι : Type} → [Fintype ι] →
    Data (d⊕Unit) ι → V d → ℝ → V d
  | 0, _, _, _, y, _ => y
  | k+1, _, _, P, y, F =>
    let q := point o y P
    let g := Error.forward f q (spacing o y P D L δ)
    let t := F-f (trial q g L)
    if t < theta P * P.h P.pick / 2 then
      run f o D L δ k (P.insert P.pick (dir g) (nonzero g)) y F
    else
      run f o D L δ k (P.decrease P.pick) (update y q g (2*L) (step P / t)) (F-step P)

variable {f : V d → ℝ} {G : V d → V d}

theorem accurate (o x : V d)
    (hd : n = Fintype.card d) (hδ : 0 < δ) (hL : 0 < L)
    (hn1 : 1 ≤ n) (hK : 0 < K) (hD : 0 < D) (hx : ‖o-x‖ ≤ D)
    (hU : U = (2*L)*D^2) (hK2 : K^2 = U/(δ/2)) (hA : A = (n*K/(n+K))*(δ/2))
    (hl : l = C / (D^2/n + A/(2*L)))
    (hq : (l * ‖o-x‖^2 + (f x+δ/2-E)^2 / U^2)/2 ≤ l * D^2/2 + 2)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ z y, ‖G z - G y‖ ≤ L*‖z-y‖)
    (k j : ℕ) (P : Data (d⊕Unit) ι) (y : V d) (F : ℝ)
    (hk : j+k = budget n K) (hj : Fintype.card ι ≤ j)
    (hb : P.live (gain*j))
    (hs : Shape P (target o x (f x+δ/2-E)) l U A E F (2*L) (δ/2))
    (hy : f y ≤ F) :
    f (run f o D L δ k P y F) - f x ≤ δ := by
  induction k generalizing ι j y F with
  | zero =>
    rw [Nat.add_zero] at hk
    subst j
    have e : f x+δ/2 = f x+δ/4 + (δ/2)/2 := by ring
    rw [e] at hs hq
    have hu := ceiling o x (f x+δ/4) hs hd (by positivity) (by positivity) hn1 hK hj
      hU hK2 hA hl hq hb
    rw [run]
    linarith
  | succ k ih =>
    let q := point o y P
    let g := Error.forward f q (spacing o y P D L δ)
    have hp := P.picked hb
    have hh := hp.1.2
    have ha := P.hA
    have he : gain*((j+1:ℕ):ℝ) = gain*j + gain := by push_cast; ring
    rw [run]
    split
    · rename_i hcut
      refine ih (j+1) _ y F (by omega) ?_ ?_ (hs.more g ?_) hy
      · rw [Fintype.card_sum,Fintype.card_unit]; omega
      · rw [he]; exact P.advanced hb _ _
      · rw [distance,← hs.2.2.1,show δ/2/2 = δ/4 by ring]
        exact Error.forward_cut (o := o) (x := x) (q := q) (z := spatial o P.pick)
          hf hc hg (by rw [← hd]; linarith) hD (by rw [norm_sub_rev]; exact hx)
          hL hh ha hδ (show theta P = _ from rfl) (hs.2.2.2.1 P.pick)
          rfl hy rfl rfl rfl hcut
    · rename_i hcap
      refine ih (j+1) _ _ _ (by omega) (by omega) ?_ hs.less ?_
      · rw [he]
        exact ⟨⟨_,P.decrease_ok _ hp.1⟩,fun z hz =>
          (add_le_add_right (hb.2 _ hp.1) _).trans (P.decrease_gain _ _ hp hz)⟩
      · have ht : 0 < theta P := by unfold theta; positivity
        have h1 := (Error.interpolate (u := trial q g L) (τ := 0)
          (show (0:ℝ) < 1/8 by norm_num) (by norm_num) hh ht hc
          (by simpa using hy : f y ≤ F+0)
          (by ring_nf; exact le_rfl : f (trial q g L) ≤ F-(F-f (trial q g L))+0)
          (le_of_not_gt hcap)).2.2
        rw [add_zero] at h1
        exact h1

end Feasibility.Free.Values
