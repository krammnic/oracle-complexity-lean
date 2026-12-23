import Feasibility.Reductions
import Feasibility.Averaging

/-! # Inexact Lipschitz minimization and the batch reduction in Appendix G.2 -/
noncomputable section
namespace Feasibility.Inexact
open scoped RealInnerProductSpace
open Reductions Profile MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {D G δ τ η τf C α : ℝ} {f : X → ℝ} {q g a y : X}

def Approx (f : X → ℝ) (D τ : ℝ) (q g : X) : Prop :=
  ∀ z, ‖z‖ ≤ D → f q + ⟪g,z-q⟫ - τ ≤ f z

theorem error_of_norm (hg : Supports f D q g) (hq : ‖q‖ ≤ D) (he : ‖a-g‖ ≤ η) :
    Approx f D (2*D*η) q a := by
  intro z hz
  have h := (real_inner_le_norm (a-g) (z-q)).trans (mul_le_mul he
    ((norm_sub_le z q).trans (add_le_add hz hq)) (norm_nonneg _) ((norm_nonneg _).trans he))
  rw [inner_sub_left] at h
  linarith only [h,hg z hz]

theorem zero (hy : ‖y‖ ≤ D) (hg : Approx f D τ q 0) : f q - f y ≤ τ := by
  have h := hg y hy
  rw [inner_zero_left, add_zero] at h
  linarith only [h]

def Row (f : X → ℝ) (D τ : ℝ) (q a : X) : Prop :=
  (D < ‖q‖ ∧ a = inward q) ∨ (‖q‖ ≤ D ∧ ∃ g, Approx f D τ q g ∧ a = inward g)

theorem preserves (hr : Row f D τ q a)
    (hbad : ‖q‖ ≤ D → δ+τ < f q - f y) {z : X} (hz : ‖z‖ ≤ D) (ho : f z - f y ≤ δ) :
    ‖a‖ = 1 ∧ 0 ≤ ⟪a,z-q⟫ := by
  rcases hr with ⟨hq,rfl⟩ | ⟨hq,g,hg,rfl⟩
  · exact outside_cut hq hz
  have hh : ⟪g,z-q⟫ < 0 := by linarith only [hg z hz,hbad hq,ho]
  have hne : g ≠ 0 := by intro h; rw [h,inner_zero_left] at hh; exact lt_irrefl _ hh
  exact ⟨inward_unit hne,inward_preserves hh.le⟩

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem selection {a b : ℝ} {x z : X} (ha : |a - f x| ≤ τf)
    (hb : |b - f z| ≤ τf) (hs : a ≤ b) (hz : f z - f y ≤ δ + τ) :
    f x - f y ≤ δ + τ + 2*τf := by
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2,hs,hz]

variable {d ι κ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]
    {N : ℕ} {u : EuclideanSpace ℝ d} {F : EuclideanSpace ℝ d → ℝ}

/-- Inexact oracle reduction for a completed cutting-plane run.
The run interface includes potential gains and endpoint comparison. -/
theorem good_query (R : Run (0 : EuclideanSpace ℝ d) D (δ/(2*G)) C α N ι κ)
    (hn : 0 < (Fintype.card d : ℝ)) (hC : 1 ≤ C) (hα : α = 10 / C)
    (hG : 0 < G) (hδ : 0 < δ) (ht : δ < G*D) (hy : ‖u‖ ≤ D)
    (hf : Regular F G D) (hrows : ∀ i, Row F D τ (R.q i) (R.a i))
    (hcount : 400*C/α * (1 + cost (Fintype.card d) ((G*D/δ)^2)) ≤ N) :
    ∃ i, ‖R.q i‖ ≤ D ∧ F (R.q i) - F u ≤ δ+τ := by
  by_contra! hbad
  let z := (1 - δ/(2*G)/D) • u
  obtain ⟨hz,hball⟩ := near_optimal_ball hy hG hδ ht hf
  have hr : 0 < δ/(2*G) := by positivity
  have hp (i : κ) (x : EuclideanSpace ℝ d) (hx : ‖x - z‖ ≤ δ/(2*G)) :=
    preserves (hrows i) (hbad i) (hball x hx).1 (hball x hx).2
  have hh := R.short hn hr hC hα z (by rwa [sub_zero])
    (fun i => (hp i z (by rw [sub_self,norm_zero]; exact hr.le)).1)
    (fun i x hx => (hp i x hx).2)
  have hc : 0 < C := by linarith
  have ha : 0 < α := by rw [hα]; positivity
  have hb := mul_le_mul_of_nonneg_left (profile_four hn G hδ D)
    (by positivity : 0 ≤ 100*C/α)
  rw [show 400*C/α = 4*(100*C/α) by ring] at hcount
  linarith only [hcount,hb,hh,show 0 < 100*C/α by positivity]

/-- At the specified batch size, the exponential tail is at most ρ/T.
The concentration inequality itself is a separate probability argument. -/
theorem batch_size {b T : ℕ} {σ ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (hd : 0 < D)
    (hs : 0 < σ) (hδ : 0 < δ)
    (hb : 64 * σ^2 * D^2 / δ^2 * Real.log (2*T/ρ) ≤ b) :
    2 * Real.exp (-(b:ℝ)*(δ/(4*D))^2/(4*σ^2)) ≤ ρ/T := by
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have he : -(b:ℝ)*(δ/(4*D))^2/(4*σ^2) ≤ -Real.log (2*T/ρ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hb
    rw [div_pow, ← mul_div_assoc, div_div,div_le_iff₀ (by positivity)]
    linarith only [hb]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  field_simp
  ring

theorem batch_error (hd : 0 < D) (hδ : 0 < δ) (hg : Supports f D q g) (hq : ‖q‖ ≤ D)
    (he : ‖a-g‖ ≤ δ/(4*D)) : Approx f D (δ/2) q a ∧ 0 < δ/2 := by
  have hh := error_of_norm hg hq he
  rw [show 2*D*(δ/(4*D)) = δ/2 by field_simp; ring] at hh
  exact ⟨hh,by positivity⟩

end Feasibility.Inexact
