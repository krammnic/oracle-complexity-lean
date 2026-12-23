import Feasibility.ReductionsIteration
import Feasibility.SimulationBox

/-! # The containing-box upper reduction in Appendix A
The explicit feasibility iteration has the optimal order when R ≤ 2r,
including the boundary R = r. For arbitrary boxes the same radius
converts the conditional cutting-plane bound to the box profile. -/
noncomputable section
namespace Feasibility.Reductions.Box
open Separation Profile Iteration
open scoped RealInnerProductSpace
variable {n : ℕ} {R r : ℝ} {S : Set (E n)} {x : E n}

def radius (n : ℕ) (R r : ℝ) : ℝ := Real.sqrt n * (R-r)

theorem center (hr : 0 < r) (hR : r ≤ R)
    (hbox : ∀ u ∈ S, Separation.Box.inside R u)
    (hb : ∀ u, ‖u-x‖ ≤ r → u ∈ S) : ‖x‖ ≤ radius n R r := by
  have hc (i : Fin n) : |x i| ≤ R-r := by
    let e : E n := EuclideanSpace.single i r
    have he : ‖e‖ = r := by simp [e,EuclideanSpace.norm_single,abs_of_pos hr]
    have hp := hbox (x+e) (hb _ (by rw [add_sub_cancel_left,he])) i
    have hm := hbox (x-e) (hb _ (by rw [sub_right_comm,sub_self,zero_sub,norm_neg,he])) i
    simp only [e,PiLp.add_apply,PiLp.sub_apply,EuclideanSpace.single_apply,ite_true,
      abs_le] at hp hm
    rw [abs_le]
    constructor <;> linarith
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg (x i)) (show ‖x i‖ ≤ R-r by
      rw [Real.norm_eq_abs]; exact hc i) 2)
  rw [← PiLp.norm_sq_eq_of_L2, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin] at h
  have h0 := sub_nonneg.mpr hR
  unfold radius
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rwa [mul_pow,Real.sq_sqrt (by positivity)]

theorem profile (hn : 0 < n) (R r : ℝ) :
    cost n ((radius n R r)^2/r^2) = n*Real.log (1+((R-r)/r)^2) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [cost,radius,mul_pow,Real.sq_sqrt hp.le,div_pow,mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']

/-- N is a public iteration budget. A negative outcome rules out any
center, without an extra bound on its norm in the output specification. -/
theorem short {O : ℕ → E n → Option (E n)} (hn : 0 < n)
    (hr : 0 < r) (hR : r ≤ R) (hu : R ≤ 2*r) (hO : Iteration.Valid S O)
    (hbox : ∀ u ∈ S, Separation.Box.inside R u) :
    let N := budget ((radius n R r)^2/r^2)
    ((∃ u, (search O r N).2 = some u ∧ u ∈ S) ∨
      ((search O r N).2 = none ∧ ¬ ∃ z, ∀ u, ‖u-z‖ ≤ r → u ∈ S)) ∧
    (N : ℝ) ≤ 1 + 2 * (n * Real.log (1+((R-r)/r)^2)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hs,hc⟩ := Iteration.separation hO hr (radius n R r)
  constructor
  · rcases hs with h|⟨he,h⟩
    · exact Or.inl h
    · refine Or.inr ⟨he,?_⟩
      rintro ⟨z,hz⟩
      exact h ⟨z,center hr hR hbox hz,hz⟩
  · rw [← profile hn]
    apply hc _ hp
    rw [radius,mul_pow,Real.sq_sqrt hp.le,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hR)
      (by linarith : R-r ≤ r) 2) hp.le

theorem general {ι κ : Type*} [Fintype ι] [Fintype κ] {C α : ℝ} {N : ℕ}
    (T : Run (0 : E n) (radius n R r) r C α N ι κ) (hn : 0 < n)
    (hr : 0 < r) (hR : r ≤ R) (hC : 1 ≤ C) (hα : α = 10 / C)
    (hbox : ∀ u ∈ S, Separation.Box.inside R u)
    (hrows : ∀ i, ‖T.a i‖ = 1 ∧ ∀ z ∈ S, 0 ≤ ⟪T.a i, z - T.q i⟫)
    (hcount : 100*C/α * (1 + n * Real.log (1+((R-r)/r)^2)) ≤ N) :
    ¬ ∃ z, ∀ u, ‖u-z‖ ≤ r → u ∈ S := by
  rintro ⟨z,hz⟩
  have hdim : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hn
  refine T.no_ball hdim hr hC hα hrows ?_ ⟨z,by rw [sub_zero]; exact center hr hR hbox hz,hz⟩
  rwa [Fintype.card_fin,profile hn]

end Feasibility.Reductions.Box
