import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Appendix G.1. Dual certificates

No centering hypothesis or accuracy promise on the weights is necessary.
For objective cuts, b i is the unnormalized weight πᵢ / ‖gᵢ‖.
For domain cuts, q j is the unnormalized weight πⱼ.
-/
noncomputable section
namespace Feasibility.Certificates
open Finset
open scoped RealInnerProductSpace
variable {X ι κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype ι] [Fintype κ] {f : X → ℝ} {D : ℝ} {u : X}

def residual (b : ι → ℝ) (g : ι → X) (q : κ → ℝ) (a : κ → X) :=
  -(∑ i, b i • g i) + ∑ j, q j • a j

def gap (D : ℝ) (b : ι → ℝ) (g x : ι → X) (q : κ → ℝ) (a : κ → X) :=
  D * ‖residual b g q a‖ + (∑ i, b i * ⟪g i, x i⟫) + D * ∑ j, q j

/-- The lower estimate holds for every comparison point in the ball. -/
theorem dual (b : ι → ℝ) (g x : ι → X) (q : κ → ℝ) (a : κ → X)
    (hb : ∀ i, 0 ≤ b i) (hq : ∀ j, 0 ≤ q j) (ha : ∀ j, ‖a j‖ = 1)
    (hu : ‖u‖ ≤ D) (hs : ∀ i, f (x i) + ⟪g i, u - x i⟫ ≤ f u) :
    (∑ i, b i * f (x i)) - (∑ i, b i) * f u ≤ gap D b g x q a := by
  let v := residual b g q a
  have hv := (real_inner_le_norm v u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg v))
  rw [mul_comm ‖v‖] at hv
  change ⟪-(∑ i, b i • g i) + ∑ j, q j • a j,u⟫ ≤ D * ‖v‖ at hv
  simp only [inner_add_left, inner_neg_left, sum_inner, real_inner_smul_left] at hv
  have hd : (∑ j, q j * (-D)) ≤ ∑ j, q j * ⟪a j,u⟫ := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hq j)
    have h := abs_real_inner_le_norm (a j) u
    rw [ha j,one_mul] at h
    exact (abs_le.mp (h.trans hu)).1
  rw [← sum_mul, mul_neg] at hd
  have hi : (∑ i, b i * (f (x i) + (⟪g i,u⟫ - ⟪g i,x i⟫))) ≤ ∑ i, b i * f u := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hb i)
    rw [← inner_sub_right]
    exact hs i
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at hi
  rw [← sum_mul] at hi
  change _ ≤ D * ‖v‖ + (∑ i, b i * ⟪g i,x i⟫) + D * ∑ j, q j
  linarith only [hi,hv,hd]

/-- Proposition G.1, with the index of a minimum explicitly produced. -/
theorem accuracy [Nonempty ι] (b : ι → ℝ) (g x : ι → X) (q : κ → ℝ) (a : κ → X)
    (hb : ∀ i, 0 ≤ b i) (hp : 0 < ∑ i, b i)
    (hq : ∀ j, 0 ≤ q j) (ha : ∀ j, ‖a j‖ = 1)
    (hu : ‖u‖ ≤ D) (hx : ∀ i, ‖x i‖ ≤ D) (hf : ConvexOn ℝ (Metric.closedBall 0 D) f)
    (hmin : ∀ z, ‖z‖ ≤ D → f u ≤ f z)
    (hs : ∀ i z, ‖z‖ ≤ D → f (x i) + ⟪g i, z - x i⟫ ≤ f z) :
    let P := ∑ i, b i
    let p := fun i => b i / P
    let z := ∑ i, p i • x i
    let B := ∑ i, p i * f (x i)
    ‖z‖ ≤ D ∧ B - gap D b g x q a / P ≤ f u ∧
    ∃ k, (∀ i, f (x k) ≤ f (x i)) ∧ f u ≤ max (f z) (f (x k)) ∧
      max (f z) (f (x k)) ≤ B := by
  intro P p z B
  have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ p i := fun i _ => div_nonneg (hb i) hp.le
  have he : ∑ i, p i = 1 := by
    change ∑ i, b i / (∑ j, b j) = 1
    rw [← sum_div, div_self hp.ne']
  have hin : ∀ i ∈ (univ : Finset ι), x i ∈ Metric.closedBall (0:X) D := by
    simpa only [Metric.mem_closedBall, dist_zero_right,mem_univ,forall_true_left] using hx
  have hz : ‖z‖ ≤ D := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hf.1.sum_mem hn he hin
  have hB : f z ≤ B := hf.map_sum_le hn he hin
  refine ⟨hz,?_,?_⟩
  · have hh : B = (∑ i, b i * f (x i))/P := by
      simp only [B,p,div_mul_eq_mul_div,sum_div]
    rw [hh, ← sub_div,div_le_iff₀ hp]
    exact sub_le_comm.mp (by
      have hd := dual b g x q a hb hq ha hu (fun i => hs i u hu)
      change (∑ i, b i * f (x i)) - P * f u ≤ _ at hd
      rwa [mul_comm (f u)])
  · obtain ⟨k,_,hk⟩ := exists_min_image univ (fun i => f (x i)) univ_nonempty
    refine ⟨k,fun i => hk i (mem_univ _),(hmin z hz).trans (le_max_left _ _), max_le hB ?_⟩
    have hh := sum_le_sum (s := univ) (fun i hi =>
      mul_le_mul_of_nonneg_left (hk i hi) (hn i hi))
    rwa [← sum_mul, he,one_mul] at hh

/-- The lifted version is valid even if the gradients only approximately balance. -/
theorem lifted (b m : ι → ℝ) (g : ι → X) (hb : ∀ i, 0 ≤ b i)
    (hp : 0 < ∑ i, b i) {y y₀ : X} {F : ℝ}
    (hD : ‖u-y₀‖ ≤ D) (hy : f y ≤ F)
    (hs : ∀ i, m i + ⟪g i,u-y₀⟫ ≤ f u) :
    f y - f u ≤ F - ((∑ i, b i * m i) - D * ‖∑ i, b i • g i‖) / (∑ i, b i) := by
  apply sub_le_sub hy
  rw [div_le_iff₀ hp,mul_comm (f u)]
  have hh := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hs i) (hb i))
  simp only [mul_add,sum_add_distrib] at hh
  rw [← sum_mul] at hh
  have he := (abs_real_inner_le_norm (∑ i, b i • g i) (u-y₀)).trans
    (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
  rw [sum_inner] at he
  simp only [real_inner_smul_left] at he
  linarith only [hh,(abs_le.mp he).1]

end Feasibility.Certificates
