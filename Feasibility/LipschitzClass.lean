import Feasibility.SimulationClass
import Feasibility.LipschitzLower

/-!
The two Lipschitz rows of Table 1. We may restrict the lower bound to
functions having a global convex extension and a continuous oracle, and
even accept outputs outside the ball if they meet the gap criterion.
A solver for the ball can ignore those extra privileges.
-/
noncomputable section
namespace Feasibility.LipschitzLower
open Screening.Cubes Disclosure.Simulation MeasureTheory Profile
open scoped RealInnerProductSpace
variable {m S k n : ℕ} {D G δ μ V₀ Q : ℝ}

/-- The gradient is a supporting slope. The Lipschitz bound is local to
the domain. The success test is the weaker, gap-only criterion. -/
def Admissible (O : Oracle m S (V n) (ℝ × V n)) (θ : World m S) (μ G D δ : ℝ) : Prop :=
  let f := fun x => (O.reply θ x).1
  let g := fun x => (O.reply θ x).2
  ∃ y : V n, ‖y‖ ≤ D ∧ (∀ x, f y ≤ f x) ∧
    ConvexOn ℝ Set.univ (fun x => f x - μ/2 * ‖x‖^2) ∧
    (∀ x z, f x + ⟪g x,z-x⟫ ≤ f z) ∧
    (∀ x z, ‖x‖ ≤ D → ‖z‖ ≤ D → |f x - f z| ≤ G * ‖x-z‖) ∧
    Continuous f ∧ Continuous g ∧ (∀ x, O.good θ x ↔ f x - f y ≤ δ)

theorem admissible (p : Parameters m S) (e : V n ≃ₗᵢ[ℝ] Data.Full m k)
    (θ : World m S) (hG : (p.data θ).a 0 = G/4) (hR : p.μ * p.R ≤ G/400)
    (hd : p.μ*D ≤ G/2) (hsize : p.R ≤ D) : Admissible (p.ambient e) θ p.μ G D p.δ := by
  obtain ⟨y,hy,hmin,hconv,hder,hgrad,hok⟩ := p.ambient_smooth e θ
  refine ⟨y,hy.trans hsize,hmin,hconv,?_,?_,?_,?_,hok⟩
  · intro x z
    let F := p.data θ
    change F.padded S k (e x) + ⟪e.symm (F.paddedGrad S k (e x)),z-x⟫ ≤ F.padded S k (e z)
    rw [e.symm.inner_map_eq_flip, map_sub]
    apply le_trans _ (F.pad_support S k (e x) (e z))
    have := F.hμ
    exact le_add_of_nonneg_right (by positivity)
  · intro x z hx hz
    have hu := geometry p θ hG hR hd (e x) (e z) (by rwa [e.norm_map])
    have hv := geometry p θ hG hR hd (e z) (e x) (by rwa [e.norm_map])
    rw [← map_sub, e.norm_map] at hu hv
    rw [norm_sub_rev z x] at hv
    exact abs_le.mpr ⟨by rw [neg_le, neg_sub]; exact hv,hu⟩
  · exact continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  · have hL : 0 ≤ p.L := p.hμ.trans p.hL.le
    have hh : LipschitzWith ⟨p.L,hL⟩ (fun x => ((p.ambient e).reply θ x).2) :=
      lipschitzWith_iff_norm_sub_le.mpr hgrad
    exact hh.continuous

variable {Ω H : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : Ω → Policy (V n) (ℝ × V n) H} {h : Ω → H}

/-- One fixed policy and initial state per tape, before the input is chosen. -/
def Solves (ν : Measure Ω) (P : Ω → Policy (V n) (ℝ × V n) H) (h : Ω → H)
    (μ G D δ Q : ℝ) : Prop :=
  ∀ {m S : ℕ} (O : Oracle m S (V n) (ℝ × V n)) (θ : World m S),
    Admissible O θ μ G D δ → PerInput ν P h Q O θ

theorem query_lower (hn : 0 < n) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hμ : 0 ≤ μ) (hd : μ*D ≤ G/2) (hQ : 0 ≤ Q)
    (hv : 0 ≤ V₀) (h₁ : V₀ ≤ (G*D/δ)^2) (h₂ : μ*δ*V₀ ≤ G^2)
    (solve : Solves ν P h μ G D δ Q) :
    1 + cost n V₀ ≤ (1 + 2948400 * 65536) * (1 + Q) := by
  rcases le_total V₀ 65536 with hl|hl
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    linarith only [coarse hn' hv hl hQ, hQ]
  have hq : 65536 ≤ max (n:ℝ) V₀ := hl.trans (le_max_right _ _)
  let m := dimension n V₀ (max (n:ℝ) V₀) 65536
  obtain ⟨hm,hmn,hmv,_,_⟩ := dimension_spec hn (by norm_num : (1:ℝ) ≤ 65536) hl hq
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨S,p,R,hμ',hδ',hsize,hR,ha,hR',hup,hs,hS⟩ :=
    tune hm hG hD hδ hμ ((le_div_iff₀ hm').mpr hmv) h₁ h₂
  let e := coordinates hmn
  have hc : (m:ℝ) * S ≤ 45 * (1 + Q) := by
    refine masked_bound hm (p.ambient_masks e) (fun θ => solve _ θ ?_)
    rw [← hμ', ← hδ']
    exact admissible p e θ (ha θ) hR (by rwa [hμ']) hsize
  have hu := from_disclosures hn (by norm_num) hl hq hQ hR' hup hs hS hc
  rw [min_eq_left (le_max_left _ _)] at hu
  exact hu

theorem ordinary (hn : 0 < n) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (solve : Solves ν P h 0 G D δ Q) :
    1 + cost n ((G*D/δ)^2) ≤ (1 + 2948400 * 65536) * (1 + Q) :=
  query_lower hn hG hD hδ le_rfl (by linarith) hQ (sq_nonneg _) le_rfl
    (by simpa using sq_nonneg G) solve

theorem strong (hn : 0 < n) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hμ : 0 < μ) (hd : μ*D ≤ G/2) (hQ : 0 ≤ Q) (solve : Solves ν P h μ G D δ Q) :
    1 + cost n (min ((G*D/δ)^2) (G^2/(μ*δ))) ≤ (1 + 2948400 * 65536) * (1 + Q) := by
  refine query_lower hn hG hD hδ hμ.le hd hQ (by positivity) (min_le_left _ _) ?_ solve
  rw [mul_comm (μ*δ)]
  exact (le_div_iff₀ (by positivity : 0 < μ*δ)).mp (min_le_right _ _)

end Feasibility.LipschitzLower
