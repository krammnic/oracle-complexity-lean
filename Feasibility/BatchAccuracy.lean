import Feasibility.Batch

/-! # Stochastic subgradients on a completed cutting-plane run -/
noncomputable section
namespace Feasibility.Batch
open MeasureTheory Reductions Profile

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {σ δ D ρ G C α : ℝ} {b T : ℕ} {d ι κ : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] [Fintype κ] {u : EuclideanSpace ℝ d} {F : EuclideanSpace ℝ d → ℝ}

/-- The conditional concentration estimate and deterministic error
conversion imply the accuracy of at least one query. As in Inexact.good_query,
a cutting-plane execution with the progress and endpoint properties is required.
The row index may depend on the entire outcome, including the sampled noise. -/
theorem accuracy (Z : Fin T → ℕ → Ω → EuclideanSpace ℝ d)
    (hZ : ∀ i j, Measurable (Z i j))
    (hT : 0 < T) (hρ : 0 < ρ) (hd : 0 < D) (hσ : 0 < σ) (hδ : 0 < δ)
    (hpos : 0 < b) (hb : 64 * σ^2 * D^2 / δ^2 * Real.log (2*T/ρ) ≤ b)
    (h : ∀ i, History ν (Z i) b σ)
    (R : Ω → Run (0 : EuclideanSpace ℝ d) D ((δ/2)/(2*G)) C α T ι κ)
    (hn : 0 < (Fintype.card d : ℝ)) (hC : 1 ≤ C) (hα : α = 10 / C)
    (hG : 0 < G) (ht : δ < G*D) (hy : ‖u‖ ≤ D) (hf : Regular F G D)
    (hrows : ∀ ω j, (D < ‖(R ω).q j‖ ∧ (R ω).a j = inward ((R ω).q j)) ∨
      (‖(R ω).q j‖ ≤ D ∧ ∃ i : Fin T, ∃ g, Supports F D ((R ω).q j) g ∧
        (R ω).a j = inward (g + (b:ℝ)⁻¹ • partialSum (Z i) b ω)))
    (hcount : 400*C/α * (1 + cost (Fintype.card d) ((G*D/(δ/2))^2)) ≤ T) :
    ν.real {ω | ¬ ∃ j, ‖(R ω).q j‖ ≤ D ∧ F ((R ω).q j) - F u ≤ δ} ≤ ρ := by
  refine le_trans (measureReal_mono ?_) (simultaneous Z hZ hT hρ hd hσ hδ hb h)
  intro ω hbad
  by_contra hmem
  have hp : (0:ℝ) < b := by exact_mod_cast hpos
  have hr (j : κ) : Inexact.Row F D (δ/2) ((R ω).q j) ((R ω).a j) := by
    rcases hrows ω j with ho|⟨hq,i,g,hg,ha⟩
    · exact Or.inl ho
    have hu : ‖partialSum (Z i) b ω‖ ≤ b*(δ/(4*D)) := by
      exact le_of_not_gt fun hgt => hmem (Set.mem_iUnion.mpr ⟨i,hgt.le⟩)
    have he : ‖g + (b:ℝ)⁻¹ • partialSum (Z i) b ω - g‖ ≤ δ/(4*D) := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact (inv_mul_le_iff₀ hp).mpr hu
    exact Or.inr ⟨hq,_,(Inexact.batch_error hd hδ hg hq he).1,ha⟩
  have hg := Inexact.good_query (R ω) hn hC hα hG (half_pos hδ) (by linarith) hy hf hr hcount
  rw [add_halves] at hg
  exact hbad hg

end Feasibility.Batch
