import Feasibility.EfficientLipschitz

/-!
# Counting every internal iteration across Lipschitz restarts

The paid count in the access theorem can be strictly smaller than the
number of controller steps, because outside-domain cuts are free of oracle
calls. This file counts the full search lists before filtering, including
corrections, deletions, and terminating probes.
-/

noncomputable section
namespace Feasibility.Efficient
open Reductions Profile FreeLipschitz
open Free (V approximate exactOracle assess cost_nonneg)

variable {d : Type} [Fintype d] [DecidableEq d] (make : Factory d)
    {D G δ τ η μ : ℝ} {y : V d} {f : V d → ℝ} {F : V d → ℝ × V d}

def ordinarySteps (F : V d → ℝ × V d) (D G δ : ℝ) : ℕ :=
  if G*D ≤ δ then 0 else (search make (assess F D) 0 D (δ/(2*G))).length

theorem ordinary_le_steps (F : V d → ℝ × V d) (D G δ : ℝ) :
    (ordinary make F D G δ).2 ≤ ordinarySteps make F D G δ := by
  unfold ordinary ordinarySteps
  split
  · exact le_rfl
  · exact List.length_filterMap_le _ _

theorem ordinary_steps_bound (hn : 0 < (Fintype.card d : ℝ)) (hD : 0 ≤ D)
    (hδ : 0 < δ) (F : V d → ℝ × V d) (G : ℝ) :
    (ordinarySteps make F D G δ : ℝ) ≤ 4*factor*(1+cost (Fintype.card d) ((G*D/δ)^2)) := by
  have hp := factor_pos
  unfold ordinarySteps
  split
  · have hc := cost_nonneg hn (sq_nonneg (G*D/δ))
    rw [Nat.cast_zero]
    positivity
  · rename_i h
    have hg := pos_of_mul_pos_left (hδ.trans (lt_of_not_ge h)) hD
    have hr : 0 < δ/(2*G) := by positivity
    refine (search_spec (assess F D) 0 make D hn hr).1.trans ?_
    rw [mul_comm 4, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [profile_four hn G hδ D]

theorem inexact_iterations (hF : approximate f D τ η F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 ≤ G) (hδ : 0 < δ) :
    let p := ordinary make F D G δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ + τ + 2*η ∧ p.2 ≤ ordinarySteps make F D G δ ∧
      (ordinarySteps make F D G δ : ℝ) ≤ 4*factor*(1+cost (Fintype.card d) ((G*D/δ)^2)) := by
  obtain ⟨ha,hb,_⟩ := inexact make hF hf hy hn hG hδ
  exact ⟨ha,hb,ordinary_le_steps make F D G δ,
    ordinary_steps_bound make hn ((norm_nonneg _).trans hy) hδ F G⟩

/-- The same restart stage with the unfiltered length as its counter. -/
def solveSteps (F : V d → ℝ × V d) (D G : ℝ) (o : V d) (B e : ℝ) : V d × ℕ :=
  ((solve make F D G o B e).1, if G*D ≤ e then 0
    else (search make (assess F D) o (B+e/(2*G)) (e/(2*G))).length)

theorem solve_steps_spec (hF : exactOracle f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 < G)
    (o : V d) (B e : ℝ) (ho : ‖y-o‖ ≤ B) (he : 0 < e) :
    let p := solveSteps make F D G o B e
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ e ∧
      (p.2 : ℝ) ≤ factor*(1+cost (Fintype.card d) (((B+e/(2*G))/(e/(2*G)))^2)) := by
  obtain ⟨ha,hb,_⟩ := solve_spec make hF hf hy hn hG o B e ho he
  refine ⟨ha,hb,?_⟩
  simp only [solveSteps]
  split
  · have hp := factor_pos
    have hc := cost_nonneg hn (sq_nonneg ((B+e/(2*G))/(e/(2*G))))
    rw [Nat.cast_zero]
    positivity
  · rw [div_pow]
    exact (search_spec (assess F D) o make _ hn (by positivity : 0 < e/(2*G))).1

section Counters
variable {X : Type*} {p q : X → ℝ → ℝ → X × ℕ}

def Counted (a b : X × ℕ) := a.1 = b.1 ∧ a.2 ≤ b.2

theorem Counted.next {a b : X × ℕ} (h : Counted a b)
    (step : ∀ o B e, Counted (p o B e) (q o B e)) (B e : ℝ) :
    Counted ((p a.1 B e).1, a.2 + (p a.1 B e).2)
      ((q b.1 B e).1, b.2 + (q b.1 B e).2) := by
  rw [h.1]
  exact ⟨(step _ _ _).1, Nat.add_le_add h.2 (step _ _ _).2⟩

variable [NormedAddCommGroup X]

theorem phases_counted (step : ∀ o B e, Counted (p o B e) (q o B e))
    (μ : ℝ) (k : ℕ) (e : ℝ) : Counted (phases p μ k e) (phases q μ k e) := by
  induction k generalizing e with
  | zero => exact step _ _ _
  | succ k ih => exact (ih (2*e)).next step _ _

theorem warm_counted (step : ∀ o B e, Counted (p o B e) (q o B e))
    (D μ e : ℝ) : Counted (warm p D μ e) (warm q D μ e) := by
  unfold warm
  split
  · exact phases_counted step _ _ _
  · exact ⟨rfl,le_rfl⟩

theorem run_counted (step : ∀ o B e, Counted (p o B e) (q o B e))
    (n D G μ δ : ℝ) : Counted (runCount p n D G μ δ) (runCount q n D G μ δ) := by
  unfold runCount
  split
  · exact step _ _ _
  split
  · exact warm_counted step _ _ _
  · exact (warm_counted step _ _ _).next step _ _

end Counters

/-- Replacing the count never changes a restart center, including for an
arbitrary oracle with no convexity or accuracy assumptions. -/
theorem same_centers (F : V d → ℝ × V d) (n D G μ δ : ℝ) :
    Counted (runCount (solve make F D G) n D G μ δ)
      (runCount (solveSteps make F D G) n D G μ δ) := by
  apply run_counted
  intro o B e
  refine ⟨rfl,?_⟩
  simp only [solveSteps, solve]
  split
  · exact le_rfl
  · exact List.length_filterMap_le _ _

theorem strong_iterations (hF : exactOracle f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u)
    (hμ : 0 < μ) (hG : 0 < G) (hcond : μ*D ≤ G/2) (hδ : 0 < δ)
    (hn : 0 < Fintype.card d) :
    let n := (Fintype.card d : ℝ)
    let p := runCount (solve make F D G) n D G μ δ
    let q := runCount (solveSteps make F D G) n D G μ δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧ p.1 = q.1 ∧ p.2 ≤ q.2 ∧
      (q.2 : ℝ) ≤ 200*factor*(1+cost n (min ((G*D/δ)^2) (G^2/(μ*δ)))) := by
  have hp : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast hn
  obtain ⟨ha,hb,hq⟩ := strongCount
    (solve_steps_spec make hF hf hy (lt_of_lt_of_le one_pos hp) hG)
    hy hc hmin hμ hG hcond hδ hp factor_pos.le
  obtain ⟨hx,hc'⟩ := same_centers make F (Fintype.card d) D G μ δ
  rw [← hx] at ha hb
  exact ⟨ha,hb,hx,hc',hq⟩

end Feasibility.Efficient
