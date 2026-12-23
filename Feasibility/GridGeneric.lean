import Feasibility.GridCount
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Generic right hand sides for a projected grid

Only values attained on faces of codimension greater than k are
excluded. Their nullity follows by padding a lower dimensional map
and applying the equal-dimensional Jacobian theorem. There is no
smoothness requirement on the entire zero fiber.
-/
noncomputable section
namespace Feasibility.Grid
open Set Filter Topology MeasureTheory Module
variable {I J : Type} [Fintype I] [Fintype J] {L D k : ℕ}
  {F : (I → ℝ) → J → ℝ} {ρ : ℝ}

theorem low_image (hlt : Fintype.card I < Fintype.card J) (hF : Differentiable ℝ F) :
    volume (range F) = 0 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hlt.le
  let g (x : J → ℝ) (i : I) := x (e i)
  have hg : Differentiable ℝ g := differentiable_pi.mpr fun i => differentiable_apply (e i)
  let A (x : J → ℝ) := fderiv ℝ g x
  let B (x : J → ℝ) := fderiv ℝ F (g x)
  have hh (x : J → ℝ) : HasFDerivWithinAt (F ∘ g) ((B x).comp (A x)) univ x :=
    ((hF (g x)).hasFDerivAt.comp x (hg x).hasFDerivAt).hasFDerivWithinAt
  have hd (x : J → ℝ) : ((B x).comp (A x)).det = 0 := by
    by_contra h
    have hinj := (((B x).comp (A x)).toContinuousLinearEquivOfDetNeZero h).injective
    have hker : LinearMap.ker (A x).toLinearMap ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [finrank_pi] using hlt)
    exact hker (LinearMap.ker_eq_bot.mpr fun a b hab => hinj (congrArg (B x) hab))
  apply measure_mono_null _ (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (f':=fun x => (B x).comp (A x)) volume (fun x _ => hh x) (fun x _ => hd x))
  rintro _ ⟨z,rfl⟩
  exact ⟨Function.extend e z 0,mem_univ _,congrArg F (funext (e.injective.extend_apply z 0))⟩

open Classical in
theorem face_null (hF : Differentiable ℝ F) (hdim : Fintype.card I = Fintype.card J + k)
    (ρ : ℝ) (c : I → Fin L) (a : I → Option Bool) (hk : k < Fintype.card (fixed a)) :
    volume (F '' face ρ c a) = 0 := by
  let U := {i // i ∉ fixed a}
  let g (x : U → ℝ) (i : I) := if h : i ∈ fixed a then target ρ c a i else x ⟨i,h⟩
  have hg : Differentiable ℝ g := by
    apply differentiable_pi.mpr
    intro i
    by_cases hi : i ∈ fixed a
    · simp only [g,dif_pos hi]; exact differentiable_const _
    · simp only [g,dif_neg hi]; exact differentiable_apply _
  have hle : Fintype.card (fixed a) ≤ Fintype.card I := Fintype.card_subtype_le _
  have hlt : Fintype.card U < Fintype.card J := by
    have he : Fintype.card U = Fintype.card I - Fintype.card (fixed a) :=
      Fintype.card_subtype_compl (fun i => i ∈ fixed a)
    omega
  apply measure_mono_null _ (low_image hlt (hF.comp hg))
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨fun i => x i.val,congrArg F ?_⟩
  funext i
  by_cases hi : i ∈ fixed a
  · exact (dif_pos hi).trans (hx i hi).symm
  · exact dif_neg hi

theorem perturb (hF : ∀ j, Poly D (fun x => F x j))
    (hdim : Fintype.card I = Fintype.card J + k) (ρ : ℝ) (L : ℕ) :
    ∃ y : ℕ → J → ℝ, (∀ n, Sparse F ρ L k (y n)) ∧ Tendsto y atTop (𝓝 0) := by
  classical
  have hf : Differentiable ℝ F := differentiable_pi.mpr fun j =>
    (hF j).smooth.differentiable le_rfl
  have h : ∀ᵐ z ∂(volume : Measure (J → ℝ)), Sparse F ρ L k z := by
    unfold Sparse
    apply ae_all_iff.mpr
    intro c
    apply ae_all_iff.mpr
    intro a
    by_cases hk : k < Fintype.card (fixed a)
    · have hn : ∀ᵐ z ∂volume, z ∉ F '' face ρ c a := by
        rw [ae_iff]; simpa using face_null hf hdim ρ c a hk
      exact hn.mono (fun z hz _ x hx he => hz ⟨x,hx,he⟩)
    · exact Eventually.of_forall fun _ ha => (hk ha).elim
  exact mem_closure_iff_seq_limit.mp (Measure.dense_of_ae h 0)

def Regular (F : (I → ℝ) → J → ℝ) (x : I → ℝ) :=
  F x = 0 ∧ Function.Surjective (fderiv ℝ F x)

theorem approx (hF : ∀ j, Poly D (fun x => F x j)) {x : I → ℝ}
    (hx : Regular F x) {y : ℕ → J → ℝ} (hy : Tendsto y atTop (𝓝 0)) (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ w, F w = y n ∧ ∀ i, |x i - w i| ≤ ρ := by
  have hc : ContDiff ℝ 1 F := contDiff_pi.mpr fun j => (hF j).smooth
  have hmap := (hc.hasStrictFDerivAt (x:=x) le_rfl).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hx.2)
  rw [hx.1] at hmap
  have hm : F '' Metric.ball x ρ ∈ 𝓝 0 := hmap ▸ image_mem_map (Metric.ball_mem_nhds x hρ)
  filter_upwards [hy hm] with n hn
  obtain ⟨w,hw,he⟩ := hn
  refine ⟨w,he,fun i => ?_⟩
  have hb := Metric.mem_ball.mp hw
  rw [dist_comm,dist_eq_norm] at hb
  exact (pi_norm_le_iff_of_nonneg hρ.le).mp hb.le i

end Feasibility.Grid
