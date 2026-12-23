import Feasibility.MeasureLipTypes
import Feasibility.LipschitzClass
import Feasibility.Separation
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Measurability of replies and success tests for lower-bound inputs

These statements concern the actual subclasses used for the lower bounds.
A Lipschitz objective alone need not make every supporting slope selection
measurable. Here the reply components are continuous by admissibility. -/

noncomputable section
namespace Feasibility.Free
open Disclosure.Simulation

variable {m S n : ℕ} {D r μ G L δ : ℝ}

section Separation
variable {O : Separation.E n → Option (Separation.E n)}

theorem sep_measurable (h : Separation.Valid D r O) : Measurable O := by
  intro U _
  exact OpensMeasurableSpace.borel_le _ (h.measurable U)

theorem sep_good_measurable (h : Separation.Valid D r O) :
    MeasurableSet {x | O x = none} :=
  OpensMeasurableSpace.borel_le _ (h.measurable {none})
end Separation

variable {O : Oracle m S (Separation.E n) (ℝ × Separation.E n)} {θ : World m S}

theorem lip_measurable (h : LipschitzLower.Admissible O θ μ G D δ) :
    Measurable (O.reply θ) := by
  obtain ⟨_,_,_,_,_,_,hf,hg,_⟩ := h
  exact hf.measurable.prodMk hg.measurable

private theorem good_measurable {y : Separation.E n}
    (hf : Continuous (fun x => (O.reply θ x).1))
    (h : ∀ x, O.good θ x ↔ (O.reply θ x).1 - (O.reply θ y).1 ≤ δ) :
    MeasurableSet {x | O.good θ x} := by
  simp only [h]
  exact measurableSet_le (hf.measurable.sub measurable_const) measurable_const

theorem lip_good_measurable (h : LipschitzLower.Admissible O θ μ G D δ) :
    MeasurableSet {x | O.good θ x} := by
  obtain ⟨_,_,_,_,_,_,hf,_,hs⟩ := h
  exact good_measurable hf hs

theorem smooth_measurable (h : Smooth O θ μ L D δ) (hL : 0 ≤ L) :
    Measurable (O.reply θ) := by
  obtain ⟨_,_,_,_,hd,hg,_⟩ := h
  have hf : Continuous (fun x => (O.reply θ x).1) :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hl : LipschitzWith ⟨L,hL⟩ (fun x => (O.reply θ x).2) :=
    lipschitzWith_iff_norm_sub_le.mpr hg
  exact hf.measurable.prodMk hl.continuous.measurable

theorem smooth_good_measurable (h : Smooth O θ μ L D δ) :
    MeasurableSet {x | O.good θ x} := by
  obtain ⟨_,_,_,_,hd,_,hs⟩ := h
  exact good_measurable (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt) hs

end Feasibility.Free
