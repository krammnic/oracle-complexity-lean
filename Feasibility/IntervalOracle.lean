import Feasibility.IntervalCalculus
import Feasibility.SimulationLift

/-! Exact values and gradients for the bounded-condition subfamily.
We reuse the disclosure simulator with one coordinate per level.
A sign chosen against the query makes the current level the last
visible one. Random offsets are present in the input space but unused. -/
noncomputable section
namespace Feasibility.Intervals
open Disclosure.Simulation Screening.Cubes
variable {n S : ℕ} {D μ L δ : ℝ}

def y (i : Fin n) (D : ℝ) (θ : World 1 S) : V n := EuclideanSpace.single i (c D θ S)

def family (i : Fin n) (S : ℕ) (μ D δ : ℝ) : Oracle 1 S (V n) (ℝ × V n) where
  reply θ x := (Bump.val μ i (F μ D θ S) x,Bump.grad μ i (G μ D θ S) x)
  good θ x := Bump.val μ i (F μ D θ S) x - Bump.val μ i (F μ D θ S) (y i D θ) ≤ δ

theorem properties (i : Fin n) (hμ : 0 < μ) (hl : 2*μ ≤ L) (hD : 0 < D)
    (θ : World 1 S) :
    Smooth (family i S μ D δ) θ μ L D δ ∧
    ∀ x : V n, μ/2 * (x i - c D θ S)^2 ≤ Bump.val μ i (F μ D θ S) x -
      Bump.val μ i (F μ D θ S) (y i D θ) := by
  obtain ⟨hb,hc,hd,hg⟩ := Bump.lift i hμ hl (derivative μ hD θ S) (lip hμ hD θ S)
    (flat μ hD θ S (c D θ S) (by rw [sub_self,abs_zero]; exact (pos hD S).le))
  refine ⟨⟨y i D θ,?_,?_,hc,hd,hg,fun _ => Iff.rfl⟩,hb⟩
  · rw [y, EuclideanSpace.norm_single,Real.norm_eq_abs]
    exact size hD θ _
  · intro x
    exact sub_nonneg.mp ((show 0 ≤ μ/2 * (x i - c D θ S)^2 by positivity).trans (hb x))

def side (x a : ℝ) : ℝ := if a ≤ x then 1 else -1

theorem bad_branch (s : Fin S) (θ : World 1 S) (x a : ℝ) (k : Fin 1)
    (h : 3*(1:ℝ)/16 ≤ raw 1 (side x a) (θ (k,s))) : 0 ≤ σ θ s * (x-a) := by
  have he : k = 0 := Subsingleton.elim _ _
  subst k
  have hh : (((θ (0,s)).2.val : ℝ)) < 64 := by
    exact_mod_cast (show (θ (0,s)).2.val < 64 by simp)
  simp only [σ,dif_pos s.isLt,raw,side] at h ⊢
  cases hs : (θ (0,s)).1 <;> by_cases ht : a ≤ x <;>
    simp [hs,ht] at h ⊢ <;> linarith

theorem reveals {θ η : World 1 S} {k : ℕ} (hD : 0 < D)
    (i : Fin n) (x : V n) (h : ∀ j < k, σ θ j = σ η j)
    (hk : k ≤ S) (hx : radius D k ≤ |x i-c D θ k|) :
    (family i S μ D δ).reply θ x = (family i S μ D δ).reply η x := by
  have hy : radius D k ≤ |x i-c D η k| := by rwa [← center_eq D h]
  have eq (b : ℝ → ℝ) (hb : ∀ {u : ℝ}, 1 ≤ |u| → b u = 0) (w : ℕ → ℝ) :
      series b w μ D θ (x i) S = series b w μ D η (x i) S := by
    rw [frozen hb w μ hD θ _ hk hx, frozen hb w μ hD η _ hk hy]
    exact series_eq b w μ D _ h
  have hf : F μ D θ S (x i) = F μ D η S (x i) :=
    eq Bump.f (fun hu => (Bump.outside hu).1) _
  have hg : G μ D θ S (x i) = G μ D η S (x i) :=
    eq Bump.g (fun hu => (Bump.outside hu).2) _
  simp only [family,Bump.val,Bump.grad,hf,hg]

theorem masks (i : Fin n) (hμ : 0 < μ) (hD : 0 < D)
    (hδ : δ < μ/2 * radius D S ^ 2) : Masks (family i S μ D δ) := by
  intro s x base
  let z := side (x i) (c D base s)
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
  have hb := bad_branch s θ (x i) (c D base s) k hlo
  rw [← center_eq D (early θ base hθ)] at hb
  have hx : radius D (s.val+1) ≤ |x i - c D θ (s.val+1)| := by
    linarith only [wrong_side D θ s.val (x i) hb,pos hD (s.val+1)]
  refine ⟨reveals hD i x hp s.isLt hx,?_⟩
  have hc := final_gap hD θ (x i) s.isLt hx
  have hh := pow_le_pow_left₀ (pos hD S).le hc 2
  rw [sq_abs] at hh
  exact not_le_of_gt (hδ.trans_le ((mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ μ/2)).trans ((properties (δ := δ) i hμ le_rfl hD θ).2 x)))

end Feasibility.Intervals

namespace Feasibility.Intervals
open Disclosure.Simulation Screening.Cubes MeasureTheory
variable {n : ℕ} {D μ L δ Q : ℝ} {Ω H : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {P : Ω → Policy (V n) (ℝ × V n) H} {h : Ω → H}

/-- One hidden sign per interval. This uses a different bump function from
the text, with identical core and support properties and a dyadic scale. -/
theorem hidden_signs (hn : 0 < n) (hD : 0 < D) (hμ : 0 < μ) (hl : 2*μ ≤ L)
    (solve : SolvesSmooth ν P h Q μ L D δ) (S : ℕ)
    (hδ : δ < μ/2 * (radius D S)^2) : (S:ℝ) ≤ 45*(1+Q) := by
  let i : Fin n := ⟨0,hn⟩
  have hh := masked_bound (by decide : 0 < 1) (masks i hμ hD hδ)
    (fun θ => solve (family i S μ D δ) θ (properties i hμ hl hD θ).1)
  simpa only [Nat.cast_one,one_mul] using hh

end Feasibility.Intervals
