import Feasibility.NearLift
import Feasibility.NearCalculus
import Feasibility.IntervalOracle

/-!
# Smooth lower bounds with a small curvature gap

The contraction is 512 times the reciprocal relative curvature gap.
The slope perturbation around the midpoint curvature stays within
half the gap between the smoothness and strong convexity parameters.
-/
noncomputable section
namespace Feasibility.Near
open Disclosure.Simulation Screening.Cubes
open Intervals (σ side bad_branch)
variable {n S : ℕ} {μ L δ : ℝ} {p : Scale}

def y (i : Fin n) (p : Scale) (θ : World 1 S) : V n := EuclideanSpace.single i (c p θ S)

def family (i : Fin n) (S : ℕ) (μ L δ : ℝ) (p : Scale) : Oracle 1 S (V n) (ℝ × V n) where
  reply θ x := (val μ L i (F ((L+μ)/2) p θ S) x,grad μ L i (G ((L+μ)/2) p θ S) x)
  good θ x := val μ L i (F ((L+μ)/2) p θ S) x - val μ L i (F ((L+μ)/2) p θ S) (y i p θ) ≤ δ

theorem properties (i : Fin n) (hμ : 0 < μ) (hl : μ < L)
    (ht : 64*((L+μ)/2) ≤ ((L-μ)/2)*p.A) (θ : World 1 S) :
    Smooth (family i S μ L δ p) θ μ L p.D δ ∧
    ∀ x : V n, μ/2 * (x i - c p θ S)^2 ≤ val μ L i (F ((L+μ)/2) p θ S) x -
      val μ L i (F ((L+μ)/2) p θ S) (y i p θ) := by
  obtain ⟨hb,hc,hd,hg⟩ := lift i hμ hl (derivative ((L+μ)/2) p θ S)
    (lip (by linarith : 0 < (L+μ)/2) (by linarith : 0 < (L-μ)/2) p ht θ S)
    (flat ((L+μ)/2) p θ S (c p θ S) (by rw [sub_self,abs_zero]; exact (pos p S).le))
  refine ⟨⟨y i p θ,?_,?_,hc,hd,hg,fun _ => Iff.rfl⟩,hb⟩
  · rw [y, EuclideanSpace.norm_single,Real.norm_eq_abs]
    exact size p θ _
  · intro x
    exact sub_nonneg.mp ((show 0 ≤ μ/2 * (x i - c p θ S)^2 by positivity).trans (hb x))

theorem reveals {θ η : World 1 S} {k : ℕ} (p : Scale)
    (i : Fin n) (x : V n) (h : ∀ j < k, σ θ j = σ η j)
    (hk : k ≤ S) (hx : radius p k ≤ |x i-c p θ k|) :
    (family i S μ L δ p).reply θ x = (family i S μ L δ p).reply η x := by
  have hy : radius p k ≤ |x i-c p η k| := by rwa [← center_eq p h]
  have eq (b : ℝ → ℝ) (hb : ∀ {u : ℝ}, 1 ≤ |u| → b u = 0) (w : ℕ → ℝ) :
      series b w ((L+μ)/2) p θ (x i) S = series b w ((L+μ)/2) p η (x i) S := by
    rw [frozen hb w ((L+μ)/2) p θ _ hk hx, frozen hb w ((L+μ)/2) p η _ hk hy]
    exact series_eq b w ((L+μ)/2) p _ h
  have hf : F ((L+μ)/2) p θ S (x i) = F ((L+μ)/2) p η S (x i) :=
    eq Bump.f (fun hu => (Bump.outside hu).1) _
  have hg : G ((L+μ)/2) p θ S (x i) = G ((L+μ)/2) p η S (x i) :=
    eq Bump.g (fun hu => (Bump.outside hu).2) _
  simp only [family,val,grad,hf,hg]

theorem masks (i : Fin n) (hμ : 0 < μ) (hl : μ < L) (p : Scale)
    (ht : 64*((L+μ)/2) ≤ ((L-μ)/2)*p.A)
    (hδ : δ < μ/2 * radius p S ^ 2) : Masks (family i S μ L δ p) := by
  intro s x base
  let z := side (x i) (c p base s)
  refine ⟨⟨1,0,fun _ => z,one_pos,le_rfl,by positivity⟩,?_⟩
  intro θ η hθ hη k he hlo _
  have early (w b : World 1 S) (heq : ∀ t, t < s → ∀ j, w (j,t) = b (j,t))
      (j : ℕ) (hj : j < s.val) : σ w j = σ b j := by
    have hu := lt_trans hj s.isLt
    simp only [σ, dif_pos hu, heq ⟨j,hu⟩ hj]
  have hp : ∀ j < s.val + 1, σ θ j = σ η j := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with ht|ht
    · exact (early θ base hθ j ht).trans (early η base hη j ht).symm
    · subst j
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      simp only [σ,dif_pos s.isLt,he]
  have hb := bad_branch s θ (x i) (c p base s) k hlo
  rw [← center_eq p (early θ base hθ)] at hb
  have hx : radius p (s.val+1) ≤ |x i - c p θ (s.val+1)| := by
    linarith only [wrong_side p θ s.val (x i) hb,pos p (s.val+1)]
  refine ⟨reveals p i x hp s.isLt hx,?_⟩
  have hc := final_gap p θ (x i) s.isLt hx
  have hh := pow_le_pow_left₀ (pos p S).le hc 2
  rw [sq_abs] at hh
  exact not_le_of_gt (hδ.trans_le ((mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ μ/2)).trans ((properties (δ := δ) i hμ hl ht θ).2 x)))


open MeasureTheory
variable {D Q : ℝ} {Ω H : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {P : Ω → Policy (V n) (ℝ × V n) H} {h : Ω → H}

/-- One bit is hidden per level of the shrinking interval. A successful
output forces disclosure of every bit, including the final level. -/
theorem hidden_signs (hn : 0 < n) (hD : 0 < D) (hμ : 0 < μ) (hl : μ < L) (hu : L ≤ 2*μ)
    (solve : SolvesSmooth ν P h Q μ L D δ) (S : ℕ)
    (hδ : δ < μ/2 * (D / (512*((L+μ)/(L-μ)))^S)^2) : (S:ℝ) ≤ 45*(1+Q) := by
  have hp := sub_pos.mpr hl
  have hratio : 3 ≤ (L+μ)/(L-μ) := (le_div_iff₀ hp).mpr (by linarith only [hu])
  let a : Scale := ⟨D,512*((L+μ)/(L-μ)),hD,by linarith only [hratio]⟩
  have ht : 64*((L+μ)/2) ≤ ((L-μ)/2)*a.A := by
    change _ ≤ ((L-μ)/2)*(512*((L+μ)/(L-μ)))
    rw [show ((L-μ)/2)*(512*((L+μ)/(L-μ))) = 256*(L+μ) by field_simp; ring]
    linarith only [hμ,hl]
  let i : Fin n := ⟨0,hn⟩
  have hh := masked_bound (by decide : 0 < 1) (masks i hμ hl a ht hδ)
    (fun θ => solve (family i S μ L δ a) θ (properties i hμ hl ht θ).1)
  simpa only [Nat.cast_one,one_mul] using hh

end Feasibility.Near
