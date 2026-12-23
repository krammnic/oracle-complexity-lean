import Feasibility.DeterminantState
import Feasibility.Reductions

/-! # Constructing the separation comparison from a terminal center -/

noncomputable section
namespace Feasibility.Endpoint

open Determinant Matrix
open scoped Matrix RealInnerProductSpace

variable {d ι κ τ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ] [Fintype τ]
variable {D r C α lam : ℝ} {N : ℕ}

def normals (a : ι → EuclideanSpace ℝ d) : Matrix ι d ℝ := Matrix.of fun i j => a i j

omit [DecidableEq d] [Fintype ι] in
theorem test_displacement (a : ι → EuclideanSpace ℝ d) (o x y : EuclideanSpace ℝ d) (i : ι) :
    (normals a *ᵥ ((⇑(y-o)) - (⇑(x-o)))) i = ⟪a i, y-x⟫ := by
  have he : (⇑(y-o)) - (⇑(x-o)) = (⇑(y-x)) := by
    funext j
    change (y j - o j) - (x j - o j) = y j - x j
    ring
  rw [he, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

omit [DecidableEq d] in
theorem ridge_const (u : EuclideanSpace ℝ d) (lam : ℝ) :
    ridgeSq (fun _ => lam) (⇑u) = lam * ‖u‖^2 := by
  simp only [ridgeSq, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  rfl

theorem separation_endpoint (S : State d ι) (o x y : EuclideanSpace ℝ d)
    (a q : ι → EuclideanSpace ℝ d) (hlam : 0 < lam)
    (hX : S.X = (⇑(x-o))) (hz : S.z = 0) (hh : S.h = 1)
    (hs : ∀ i, S.s i = S.ρ i + ⟪a i, x - q i⟫)
    (hcenter : S.Centered (fun _ => lam) (normals a) 0)
    (ht : ∀ i, 0 ≤ ⟪a i, y - q i⟫)
    (ha : S.affineAt (⇑(y-o)) ≤ 0) :
    let t := fun i => S.ρ i + ⟪a i, y - q i⟫
    S.value (fun _ => lam) (normals a) 1 0 ≤ lam * ‖y-o‖^2 / 2 +
      Real.log ((gram (fun _ => lam) (rows t a)).det / lam ^ (Fintype.card d)) / 2 + 1 := by
  let t := fun i => S.ρ i + ⟪a i, y - q i⟫
  have hi : S.slackAt (normals a) (⇑(y-o)) = t := by
    funext i
    rw [State.slackAt, hs, hX, test_displacement]
    unfold t
    rw [inner_sub_right, inner_sub_right, inner_sub_right]
    ring
  have hcap : S.capAt (⇑(y-o)) = 1 := by rw [State.capAt, hh, hz, zero_dotProduct, add_zero]
  have h := S.comparison_one (fun _ => hlam) one_pos le_rfl hcenter (⇑(y-o))
    (fun i => by rw [hi]; exact le_add_of_nonneg_right (ht i)) (by rw [hcap]; norm_num) ha
  have hzero : cap 1 0 1 = 0 := by norm_num [cap]
  rw [hi, hcap, hzero, add_zero, ridge_const, volume, det_diagonal, Finset.prod_const,
    Finset.card_univ] at h
  exact h

/-- An uncapped terminal state and its record of tangents construct the
run interface used by all separation and Lipschitz reductions. The
potential comparison in Reductions.Run is proved here. The gains and
centering invariants still have to be maintained by the iteration. -/
def centeredRun
    (o x : EuclideanSpace ℝ d) (D r C α : ℝ) (N : ℕ) (S : State d ι)
    (q a : κ → EuclideanSpace ℝ d) (ρ : κ → ℝ) (active : ι ↪ κ)
    (P : ℕ → ℝ) (hcount : Fintype.card κ ≤ N) (hρ : ∀ i, 0 < ρ i)
    (hstart : 0 ≤ P 0) (hgains : ∀ j < N, P j + α ≤ P (j+1))
    (hlam : 0 < lam) (hlam' : lam = C / (D^2/(Fintype.card d : ℝ) + r^2))
    (hX : S.X = (⇑(x-o))) (hz : S.z = 0) (hh : S.h = 1)
    (hshift : ∀ i, S.ρ i = ρ (active i))
    (hs : ∀ i, S.s i = S.ρ i + ⟪a (active i), x - q (active i)⟫)
    (hcenter : S.Centered (fun _ => lam) (normals (a ∘ active)) 0)
    (hvalue : P N = S.value (fun _ => lam) (normals (a ∘ active)) 1 0)
    (deleted : τ → κ) (refDrop slackDrop : τ → ℝ)
    (hr : ∀ i, 0 < refDrop i) (hd : ∀ i, 0 < slackDrop i)
    (harchive : ∀ y : EuclideanSpace ℝ d, S.affineAt (⇑(y-o)) =
      ∑ i, (row 0 (ρ (deleted i)) (refDrop i) (slackDrop i) +
        slope 0 (refDrop i) (slackDrop i)
          (ρ (deleted i) + ⟪a (deleted i), y - q (deleted i)⟫))) :
    Reductions.Run o D r C α N ι κ where
  q := q
  a := a
  ρ := ρ
  active := active
  count := hcount
  positive := hρ
  potential := P
  start := hstart
  gains := hgains
  endpoint := by
    intro y _ ht
    have ha := S.affine_nonpos (⇑(y-o)) (ρ ∘ deleted) refDrop slackDrop
      (fun i => ρ (deleted i) + ⟪a (deleted i), y - q (deleted i)⟫)
      (fun i => hρ _) hr hd (fun i => le_add_of_nonneg_right (ht _)) (harchive y)
    have h := separation_endpoint S o x y (a ∘ active) (q ∘ active) hlam hX hz hh hs
      hcenter (fun i => ht _) ha
    dsimp only at h ⊢
    rw [hvalue, ← hlam']
    simpa only [hshift, Function.comp_apply] using h

end Feasibility.Endpoint
