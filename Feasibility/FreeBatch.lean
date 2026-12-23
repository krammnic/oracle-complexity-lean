import Feasibility.FreeBatchRound

/-!
The unrestricted stochastic Lipschitz solver. The trace requires only the
vectors from the sampled batches. If exact values are available the solver
can also select the best queried point. The batch law may change with the
history and is not required to be independent across calls.
-/

noncomputable section
namespace Feasibility.FreeBatch
open Free Reductions Profile MeasureTheory Batch
variable {d : Type} [Fintype d] [DecidableEq d] {Ω : Type*}
    {D G δ σ ρ : ℝ} {b T : ℕ} {u : V d} {f : V d → ℝ} {X Z : Stream d Ω}

def size (T : ℕ) (D δ σ ρ : ℝ) : ℕ :=
  max 1 ⌈64 * σ^2 * D^2 / δ^2 * Real.log (2*T/ρ)⌉₊

theorem size_pos (T : ℕ) (D δ σ ρ : ℝ) : 0 < size T D δ σ ρ :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem size_ge (T : ℕ) (D δ σ ρ : ℝ) :
    64 * σ^2 * D^2 / δ^2 * Real.log (2*T/ρ) ≤ (size T D δ σ ρ : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

/-- The subgradient requirement is imposed only on actual requests.
Neither a counterfactual distribution at every point nor a single map
that agrees with every noisy reply is needed. -/
def Observed (f : V d → ℝ) (X Z : Stream d Ω) (b : ℕ) (D G δ : ℝ) (ω : Ω) :=
  ∀ a ∈ trace X b D G δ ω, ∃ g, Supports f D a.2 g ∧
    ∀ j < b, X a.1 j ω = g + Z a.1 j ω

def select (f : V d → ℝ) (L : Transcript d) := best (L.map fun a => (a.2,f a.2))

def Success (f : V d → ℝ) (u : V d) (δ : ℝ) (L : Transcript d) :=
  (∃ i, (i,select f L) ∈ L) ∧ f (select f L) - f u ≤ δ

omit [Fintype d] [DecidableEq d] in
theorem selection {L : Transcript d} (h : ∃ a ∈ L, f a.2 - f u ≤ δ) : Success f u δ L := by
  obtain ⟨a,ha,hh⟩ := h
  let R := L.map fun z => (z.2,f z.2)
  have he : (a.2,f a.2) ∈ R := List.mem_map.mpr ⟨a,ha,rfl⟩
  obtain ⟨b,hb,hb'⟩ := best_spec he
  obtain ⟨⟨i,x⟩,hx,heq⟩ := List.mem_map.mp hb
  change (x,f x) = (select f L,b) at heq
  rw [Prod.mk.injEq] at heq
  rw [heq.1] at hx
  rw [← heq.2, heq.1] at hb'
  exact ⟨⟨i,hx⟩,by linarith⟩

omit [DecidableEq d] in
theorem mean_eq {i : ℕ} {ω : Ω} {g : V d} (hb : 0 < b)
    (h : ∀ j < b, X i j ω = g + Z i j ω) :
    mean X b i ω = g + (b:ℝ)⁻¹ • partialSum (Z i) b ω := by
  have he : partialSum (X i) b ω = ∑ j ∈ Finset.range b, (g + Z i j ω) :=
    Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at he
  unfold mean
  rw [he,smul_add, inv_smul_smul₀ (by positivity : (b:ℝ) ≠ 0)]
  rfl

/-- On the simultaneous concentration event, the batch and rounding
errors give the required inexact support at every visited point. -/
theorem on_event (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 < G)
    (hδ : 0 < δ) (hd : 0 < D) (ht : δ < G*D) (hy : ‖u‖ ≤ D) (hf : Regular f G D)
    (hb : 0 < b) (ω : Ω) (ho : Observed f X Z b D G δ ω)
    (he : ∀ i < rounds (Fintype.card d) D G δ,
      ‖partialSum (Z i) b ω‖ ≤ b*(δ/(4*D))) :
    Success f u δ (trace X b D G δ ω) := by
  apply selection
  apply deterministic hn hG hδ ht hy hf
  intro a ha
  obtain ⟨g,hg,hx⟩ := ho a ha
  obtain ⟨_,hi,hq⟩ := (queries_bound D G δ (reading X b D δ ω)).2.2 a ha
  rw [zero_add] at hi
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have h₁ : ‖mean X b a.1 ω - g‖ ≤ δ/(4*D) := by
    rw [mean_eq hb hx, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (inv_mul_le_iff₀ hp).mpr (he _ hi)
  have h₂ : ‖reading X b D δ ω a.1 - mean X b a.1 ω‖ ≤ δ/(8*D) :=
    error (by positivity) _
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂ h₁)
  have hh' := Inexact.error_of_norm hg hq hh
  rw [show 2*D*(δ/(8*D)+δ/(4*D)) = 3*δ/4 by field_simp; ring] at hh'
  exact hh'

variable [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- End-to-end statement for the explicit transcript. The first bound
controls the total available iteration slots. Each actual in-domain query
consumes one batch. The last line proves a high-probability guarantee for
the event of selecting an accurate member of the queried list. -/
theorem accuracy (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 < G)
    (hδ : 0 < δ) (hd : 0 < D) (ht : δ < G*D) (hy : ‖u‖ ≤ D) (hf : Regular f G D)
    (hρ : 0 < ρ) (hσ : 0 < σ)
    (hX : ∀ i j, Measurable (X i j)) (hZ : ∀ i j, Measurable (Z i j))
    (hT : T = rounds (Fintype.card d) D G δ) (hb : b = size T D δ σ ρ)
    (ho : ∀ᵐ ω ∂ν, Observed f X Z b D G δ ω)
    (h : ∀ i < T, History ν (Z i) b σ) :
    (T:ℝ) ≤ 64*factor*(1+cost (Fintype.card d) ((G*D/δ)^2)) ∧
    (∀ ω, Bounded 0 T D (trace X b D G δ ω)) ∧
    MeasurableSet {ω | Success f u δ (trace X b D G δ ω)} ∧
    1-ρ ≤ ν.real {ω | Success f u δ (trace X b D G δ ω)} := by
  subst T
  subst b
  let T := rounds (Fintype.card d) D G δ
  let b := size T D δ σ ρ
  let S := {ω | Success f u δ (trace X b D G δ ω)}
  have hm : MeasurableSet S := measurable_trace hX b D G δ (Success f u δ)
  obtain ⟨hpos,hcost⟩ := rounds_bound hn hG hδ D
  refine ⟨hcost, fun ω => queries_bound D G δ _, hm, ?_⟩
  let A := ⋃ i : Fin T, {ω | b*(δ/(4*D)) ≤ ‖partialSum (Z i.val) b ω‖}
  have hp : ν.real A ≤ ρ := simultaneous (fun i : Fin T => Z i.val) (fun i => hZ _)
    hpos hρ hd hσ hδ (size_ge T D δ σ ρ) (fun i => h i.val i.isLt)
  have hi : Sᶜ ≤ᵐ[ν] A := by
    filter_upwards [ho] with ω hw
    intro hs
    by_contra hgood
    apply hs
    apply on_event hn hG hδ hd ht hy hf (size_pos _ _ _ _ _) ω hw
    intro i hi
    exact le_of_not_ge (fun hh => hgood (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hh⟩))
  have hc : ν.real Sᶜ ≤ ν.real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hi)
  rw [measureReal_compl hm, show ν.real Set.univ = 1 by simp [measureReal_def]] at hc
  change 1-ρ ≤ ν.real S
  linarith only [hc,hp]

end Feasibility.FreeBatch
