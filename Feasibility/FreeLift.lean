import Feasibility.FreeSearch
import Feasibility.FreeCap
import Feasibility.DeterminantRun

/-! # The lifted search invariant and its terminal comparison -/
noncomputable section
namespace Feasibility.Free.Lift
open Determinant Endpoint Edits Matrix Reductions Profile
open scoped Matrix RealInnerProductSpace
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
variable {l U A E F L δ D K n : ℝ}

def spatial (o : V d) (p : (d⊕Unit) → ℝ) := o + unpack (fun j => p (.inl j))
def dir (g : V d) : (d⊕Unit) → ℝ := Sum.elim (fun i => -g i) (fun _ => 1)
omit [Fintype d] [DecidableEq d] in
theorem nonzero (g : V d) : dir g ≠ 0 := by
  intro he
  exact one_ne_zero (show (1:ℝ) = 0 from congrFun he (.inr ()))

omit [DecidableEq d] in
theorem distance (g o x : V d) (b E : ℝ) (p : (d⊕Unit) → ℝ) :
    dir g ⬝ᵥ (target o x (b-E) - p) =
    ⟪g,spatial o p-x⟫ + (b-(E+p (.inr ()))) := by
  rw [dotProduct,Fintype.sum_sum_type]
  simp only [dir,target,Sum.elim_inl,Sum.elim_inr,Pi.sub_apply,Fintype.sum_unique,one_mul]
  have h : ∑ j, -g j * ((x-o) j - p (.inl j)) =
      (⇑g) ⬝ᵥ (⇑(spatial o p-x)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change -g j * (x j-o j-p (.inl j)) = g j * (o j+p (.inl j)-x j)
    ring
  rw [h,dot]
  change ⟪g,spatial o p-x⟫ + (b-E-p (.inr ())) = _
  ring

def Shape (P : Data (d⊕Unit) ι) (u : (d⊕Unit) → ℝ) (l U A E F L δ : ℝ) :=
  P.l = liftedRidge l U ∧ P.U=U ∧ P.A=A ∧ (∀ p, P.h p= F-(E+p (.inr ()))) ∧
  ∀ i, ∃ g : V d, P.M i = dir g ∧ P.ρ i + (δ/2 + ‖g‖ * Real.sqrt (A/L)) ≤ P.s u i

variable {P : Data (d⊕Unit) ι} {u : (d⊕Unit) → ℝ}

theorem Shape.more (hs : Shape P u l U A E F L δ) (g : V d)
    (hg : δ/2 + ‖g‖ * Real.sqrt (A/L) ≤ dir g ⬝ᵥ (u-P.pick)) :
    Shape (P.insert P.pick (dir g) (nonzero g)) u l U A E F L δ := by
  obtain ⟨hl,hu,ha,hh,hr⟩ := hs
  refine ⟨hl,hu,ha,hh,?_⟩
  rw [P.inserted_slack]
  rintro (i|i)
  · exact hr i
  · exact ⟨g,rfl,add_le_add_left hg _⟩

def step (P : Data (d⊕Unit) ι) := (1/8)*(P.h P.pick/(P.h P.pick+P.A))*P.h P.pick

theorem Shape.less (hs : Shape P u l U A E F L δ) :
    Shape (P.decrease P.pick) u l U A E (F-step P) L δ := by
  obtain ⟨hl,hu,ha,hh,hr⟩ := hs
  refine ⟨hl,hu,ha,?_,hr⟩
  intro p
  rw [P.decrease_h, hh p, step]
  ring

theorem ceiling (o x : V d) (b : ℝ)
    (hs : Shape P (target o x (b+δ/2-E)) l U A E F L δ)
    (hd : n = Fintype.card d) (hδ : 0 < δ) (hL : 0 < L)
    (hn1 : 1 ≤ n) (hK : 0 < K) (hT : Fintype.card ι ≤ budget n K)
    (hU : U = L*D^2) (hK2 : K^2 = U/δ) (hA : A = (n*K/(n+K))*δ)
    (hl : l = C / (D^2/n + A/L))
    (hq : (l * ‖o-x‖^2 + (b+δ/2-E)^2 / U^2)/2 ≤ l * D^2/2 + 2)
    (hb : P.live (gain*budget n K)) : F ≤ b+δ := by
  by_contra! hbad
  have hn : 0 < n := by linarith
  have hp : 0 < C := by norm_num [C]
  have hApos : 0 < A := by rw [hA]; positivity
  have hlam : 0 < l := by rw [hl]; positivity
  obtain ⟨hl',hu,ha,hh,hr⟩ := hs
  let v := target o x (b+δ/2-E)
  choose G hG hrow using hr
  have he : P.M = liftedNormals G := funext hG
  have hh' : δ/2 ≤ P.h v := by
    rw [hh]
    change δ/2 ≤ F-(E+(b+δ/2-E))
    linarith
  have hs' (i : ι) : P.ρ i ≤ P.s v i :=
    (le_add_of_nonneg_right (show 0 ≤ δ/2 + ‖G i‖ * Real.sqrt (A/L) by positivity)).trans (hrow i)
  have h1 := hb.2 v ⟨fun i => (P.hρ i).trans_le (hs' i),by linarith⟩
  have h2 := P.for_comparison v hs'
  rw [hl',hu,ha,he,lifted_slacks,volume,cap] at h2
  have hrv : ridgeSq (liftedRidge l U) v = _ := ridge_target o x (b+δ/2-E) l U
  rw [hrv] at h2
  have ht := lifted_bound (P.s v) G (hd ▸ hn) hlam (hu ▸ P.hU)
  rw [← hd,liftedLog] at ht
  apply not_lt_of_ge (budget_ge n K)
  apply Smooth.comparison_cutoff (P.s v) G hδ hL hn1 hK Cpos (Nat.cast_le.mpr hT)
    rfl gain_eq hU hK2 hA hl hh' (fun i => (le_add_of_nonneg_left (P.hρ i).le).trans (hrow i))
  linarith only [h1,h2,hq,ht]

end Feasibility.Free.Lift
