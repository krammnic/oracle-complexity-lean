import Feasibility.GateDegree
import Feasibility.GateBaire
import Feasibility.BlockCharts

/-!
# The rational objective on a guarded component

The open constraints are polynomial guards. Their product dies on
every finite boundary point of the component, and one extra power of
the quadratic denominator controls the behavior at infinity.
-/
noncomputable section
namespace Feasibility
open Set Metric BlockWitness

namespace Grid
variable {I : Type} {D : ℕ} {f : (I → ℝ) → ℝ}

theorem Poly.growth (h : Poly D f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x R, 1 ≤ R → (∀ i, |x i| ≤ R) → |f x| ≤ C * R^D := by
  induction h with
  | const c => exact ⟨|c|,abs_nonneg _,fun _ _ _ _ => by simp⟩
  | var i => exact ⟨1,by norm_num,fun _ _ _ ht => by simpa using ht i⟩
  | add _ _ hl hr =>
    obtain ⟨a,ha,h₁⟩ := hl
    obtain ⟨b,hb,h₂⟩ := hr
    refine ⟨a+b,add_nonneg ha hb,fun x R hR hx => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h₁ x R hR hx) (h₂ x R hR hx))
  | mul _ _ hl hr =>
    obtain ⟨a,ha,h₁⟩ := hl
    obtain ⟨b,hb,h₂⟩ := hr
    refine ⟨a*b,mul_nonneg ha hb,fun x R hR hx => ?_⟩
    rw [abs_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul (h₁ x R hR hx) (h₂ x R hR hx) (abs_nonneg _) (by positivity)
  | up _ hD ih =>
    obtain ⟨C,hC,hb⟩ := ih
    exact ⟨C,hC,fun x R hR hx => (hb x R hR hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hD) hC)⟩

theorem Poly.analytic_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : Poly D f) (v : X → I → ℝ) (x : X) (hv : ∀ i, AnalyticAt ℝ (fun t => v t i) x) :
    AnalyticAt ℝ (fun t => f (v t)) x := by
  induction h with
  | const => exact analyticAt_const
  | var i => exact hv i
  | add _ _ hl hr => exact hl.add hr
  | mul _ _ hl hr => exact hl.mul hr
  | up _ _ ih => exact ih

end Grid
namespace Gate
variable {J K A : Type} [Fintype A] {p c m D : ℕ} {u : Vec p → Vec m}
  (B : Branch u (Vec c) J K) (P : A → (Fin p → ℝ) → ℝ)

def radial (x : Vec p) := 1 + ‖x‖^2

theorem radial_pos (x : Vec p) : 0 < radial x := by unfold radial; positivity

theorem radial_at (x : Vec p) : AnalyticAt ℝ radial x := by
  have he : (radial : Vec p → ℝ) = fun y => 1 + ∑ i, y i ^ 2 := by
    ext y
    simp [radial,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
  rw [he]
  exact analyticAt_const.add (Finset.analyticAt_sum Finset.univ
    (f := fun i (y : Vec p) => y i ^ 2)
    (fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) i).analyticAt x).pow 2))

def numerator (x : Fin p → ℝ) := ∏ i, P i x

def score (D : ℕ) (x : Vec p) :=
  numerator P x / radial x ^ (Fintype.card A * D + 1)

theorem numerator_poly (hP : ∀ i, Grid.Poly D (P i)) :
    Grid.Poly (Fintype.card A * D) (numerator P) := by
  simpa only [Finset.card_univ,numerator] using
    Grid.Poly.prod (f := P) Finset.univ (fun i _ => hP i)

theorem score_at (hP : ∀ i, Grid.Poly D (P i)) (x : Vec p) :
    AnalyticAt ℝ (score P D) x :=
  ((numerator_poly P hP).analytic_comp (fun y : Vec p => (fun i => y i)) x
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) i).analyticAt x)).div
    ((radial_at x).pow _) (pow_ne_zero _ (radial_pos x).ne')

theorem score_bound (hP : ∀ i, Grid.Poly D (P i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, score P D x * radial x ≤ C := by
  obtain ⟨C,hC,hb⟩ := (numerator_poly P hP).growth
  refine ⟨C,hC,fun x => ?_⟩
  have hr : 1 ≤ radial x := by simp [radial, sq_nonneg]
  have h₁ : ‖x‖ ≤ radial x := by unfold radial; nlinarith [sq_nonneg (‖x‖-1)]
  have h₂ (i) : |x i| ≤ radial x := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans h₁
  have h := (le_abs_self _).trans (hb x (radial x) hr h₂)
  unfold score
  rw [pow_succ, div_mul_eq_div_div, div_mul_cancel₀ _ (radial_pos x).ne']
  exact (div_le_iff₀ (pow_pos (radial_pos x) _)).mpr h

variable (hW : ∀ x : Vec p, x ∈ B.W ↔ ∀ i, 0 < P i x)
         (hP : ∀ i, Grid.Poly D (P i))

include hW in
theorem score_pos {x : Vec p} (hx : x ∈ B.W) (D : ℕ) : 0 < score P D x :=
  div_pos (Finset.prod_pos fun i _ => (hW x).mp hx i) (pow_pos (radial_pos x) _)

include hW hP in
theorem score_boundary {x : Vec p} (hx : x ∈ B.level) (z : Vec p)
    (hz : z ∈ closure (B.sheet x)) (hout : z ∉ B.sheet x) : score P D z = 0 := by
  have hs : B.sheet x ⊆ B.level := connectedComponentIn_subset _ _
  have hp : x ∈ B.sheet x := mem_connectedComponentIn hx
  have he : B.g z = 0 :=
    closure_minimal (fun y hy => (hs hy).2)
      (isClosed_eq (continuous_iff_continuousAt.mpr fun y =>
        (B.analytic y).continuousAt) continuous_const) hz
  have hn : z ∉ B.W := by
    intro hw
    have hh : IsPreconnected (insert z (B.sheet x)) :=
      (show IsPreconnected (B.sheet x) from isPreconnected_connectedComponentIn).subset_closure
        (subset_insert _ _) (insert_subset hz subset_closure)
    exact hout (hh.subset_connectedComponentIn (mem_insert_of_mem _ hp)
      (insert_subset (show z ∈ B.level from ⟨hw,he⟩) hs) (mem_insert _ _))
  rw [hW] at hn
  push_neg at hn
  obtain ⟨i,hi⟩ := hn
  have hc : Continuous (fun y : Vec p => P i y) :=
    continuous_iff_continuousAt.mpr fun y =>
      ((hP i).analytic_comp (fun t : Vec p => (fun j => t j)) y
        (fun j => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) j).analyticAt y)).continuousAt
  have hn' : 0 ≤ P i z := closure_minimal
    (fun y hy => ((hW y).mp (hs hy).1 i).le) (isClosed_le continuous_const hc) hz
  have hz' : numerator P z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi hn')
  rw [score,hz',zero_div]

include hW hP in
theorem compact_score {x : Vec p} (hx : x ∈ B.level) {a : ℝ} (ha : 0 < a) :
    IsCompact {z ∈ B.sheet x | a ≤ score P D z} := by
  obtain ⟨C,_,hb⟩ := score_bound P hP
  apply compact_level (continuous_iff_continuousAt.mpr fun y =>
    (score_at P hP y).continuousAt) ha
    (fun z hz hn => (score_boundary B P hW hP hx z hz hn).le)
    (isCompact_closedBall 0 (C/a))
  intro z _ hz
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ ha,mul_comm]
  have hnorm : ‖z‖ ≤ radial z := by unfold radial; nlinarith [sq_nonneg (‖z‖-1)]
  exact (mul_le_mul hz hnorm (norm_nonneg _) (ha.le.trans hz)).trans (hb z)


variable (hu : ∀ x, AnalyticAt ℝ u x)
  {δ : ℝ} (x : Vec p) (hx : x ∈ B.path)
  (hd : B.sheet x ⊆ closure (B.sheet x ∩ B.path))
  (hn : ∀ y ∈ B.sheet x ∩ B.path, ¬ (δ/2 < ‖u y-u x‖ ∧ ‖u y-u x‖ < δ))

/-- A concrete objective, dense paths and analytic equations supply the
sheet used by the regular-tilt and trial-reduction arguments. -/
def trialSheet : Sheet (Vec p) m δ where
  D := B.sheet x
  trial := x
  mem := mem_connectedComponentIn (B.path_le hx)
  connected := isPreconnected_connectedComponentIn
  u := u
  projection := continuous_iff_continuousAt.mpr fun y => (hu y).continuousAt
  paths := B.sheet x ∩ B.path
  dense := hd
  noReplay := hn
  f := score P D
  positive := score_pos B P hW hx.1.1 D
  cont := (continuous_iff_continuousAt.mpr fun y => (score_at P hP y).continuousAt).continuousOn
  compact := compact_score B P hW hP (B.path_le hx)
    (half_pos (score_pos B P hW hx.1.1 D))

def trialLevel : (trialSheet B P hW hP hu x hx hd hn).Level c where
  W := B.W
  G := B.g
  guards := B.openW
  component := rfl
  projection y _ := (hu y).contDiffAt
  equations y _ := (B.analytic y).contDiffAt
  smooth y _ := (score_at P hP y).contDiffAt
  rank := (B.regular hu x).rank

end Gate
end Feasibility
