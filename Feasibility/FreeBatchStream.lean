import Feasibility.FreeBatch

/-!
Generate sample streams causally from a fixed supporting oracle plus
noise, and prove that the provisional transcripts used to determine
the next sample agree with the resulting adaptive computation.
-/
noncomputable section
namespace Feasibility.FreeBatch
open Free Reductions Profile MeasureTheory Batch
open scoped Classical
variable {d : Type} [Fintype d] [DecidableEq d] {Ω : Type*}
    {D G δ σ ρ : ℝ} {b T : ℕ} {u : V d} {f : V d → ℝ} {Z : Stream d Ω}
    {g : ℕ → V d → V d}

def request (i : ℕ) (L : Transcript d) := ∃ x, (i,x) ∈ L

def center (g : ℕ → V d → V d) (i : ℕ) (L : Transcript d) :=
  if h : request i L then g i (Classical.choose h) else 0

/-- At stage i, preview the next query by padding all future slots with
zeros. Call the oracle only if this iteration asks for samples. -/
def generate (g : ℕ → V d → V d) (Z : Stream d Ω) (b : ℕ) (D G δ : ℝ) :
    ℕ → Stream d Ω
  | 0 => fun _ _ _ => 0
  | i+1 =>
    let X := generate g Z b D G δ i
    let L := trace X b D G δ
    fun t j ω => if t = i ∧ j < b then
      if request i (L ω) then center g i (L ω) + Z i j ω else 0
      else X t j ω

theorem stable {i k : ℕ} (h : i ≤ k) (t : ℕ) (ht : t < i) (j : ℕ) (ω : Ω) :
    generate g Z b D G δ k t j ω = generate g Z b D G δ i t j ω := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [generate]
    simp only [if_neg (by omega : ¬(t = k ∧ j < b))]
    exact ih

theorem preview {i k : ℕ} (h : i ≤ k) (ω : Ω) (x : V d) :
    (i,x) ∈ trace (generate g Z b D G δ k) b D G δ ω ↔
    (i,x) ∈ trace (generate g Z b D G δ i) b D G δ ω :=
  predictable (fun t ht j _ => stable h t ht j ω) x

theorem receive {i k : ℕ} (h : i < k) (ω : Ω) {x : V d}
    (hx : (i,x) ∈ trace (generate g Z b D G δ k) b D G δ ω) (j : ℕ) (hj : j < b) :
    generate g Z b D G δ k i j ω = g i x + Z i j ω := by
  let X := generate g Z b D G δ i
  let L := trace X b D G δ ω
  have hm : (i,x) ∈ L := (preview h.le ω x).mp hx
  have hr : request i L := ⟨x,hm⟩
  have hn : (L.map Prod.fst).Nodup :=
    (queries_bound D G δ (reading X b D δ ω)).2.1
  have he : (i,Classical.choose hr) = (i,x) :=
    List.inj_on_of_nodup_map hn (Classical.choose_spec hr) hm rfl
  have hg : center g i L = g i x := by
    rw [center,dif_pos hr,(Prod.mk.inj he).2]
  rw [stable (i:=i+1) h i (by omega) j ω,generate]
  change (if i = i ∧ j < b then if request i L then center g i L + Z i j ω else 0
    else X i j ω) = _
  rw [if_pos (And.intro rfl hj),if_pos hr,hg]

theorem unused {i k : ℕ} (h : i < k) (ω : Ω)
    (hx : ¬request i (trace (generate g Z b D G δ k) b D G δ ω)) (j : ℕ) (hj : j < b) :
    generate g Z b D G δ k i j ω = 0 := by
  have hn : ¬request i (trace (generate g Z b D G δ i) b D G δ ω) := by
    rintro ⟨x,hx'⟩
    exact hx ⟨x,(preview h.le ω x).mpr hx'⟩
  rw [stable (i:=i+1) h i (by omega) j ω,generate]
  simp [hj,hn]

theorem observed (hg : ∀ i x, ‖x‖ ≤ D → Supports f D x (g i x))
    (hT : T = rounds (Fintype.card d) D G δ) (ω : Ω) :
    Observed f (generate g Z b D G δ T) Z b D G δ ω := by
  rintro ⟨i,x⟩ hx
  have hh := (queries_bound D G δ (reading (generate g Z b D G δ T) b D δ ω)).2.2 (i,x) hx
  have hi : i < T := by rw [hT]; simpa using hh.2.1
  exact ⟨g i x,hg i x hh.2.2,receive hi ω hx⟩

variable [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem measurable_generate (hZ : ∀ i j, Measurable (Z i j))
    (g : ℕ → V d → V d) (b : ℕ) (D G δ : ℝ) (k : ℕ) :
    ∀ i j, Measurable (generate g Z b D G δ k i j) := by
  induction k with
  | zero =>
    intro i j
    rw [generate]
    exact measurable_const
  | succ k ih =>
    intro i j
    let X := generate g Z b D G δ k
    let L := trace X b D G δ
    have hc : Measurable (fun ω => center g k (L ω)) := by
      intro A _
      exact measurable_trace ih b D G δ (fun l => center g k l ∈ A)
    have hm : MeasurableSet {ω | request k (L ω)} := measurable_trace ih b D G δ (request k)
    rw [generate]
    by_cases h : i = k ∧ j < b
    · simp only [if_pos h]
      exact Measurable.ite hm (hc.add (hZ k j)) measurable_const
    · simp only [if_neg h]
      exact ih i j

/-- A fixed supporting oracle and a noise process determine the whole
adaptive run. There is no assumption of a completed transcript or
measurability of a continuum of chosen potential minimizers. -/
theorem stochastic (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 < G)
    (hδ : 0 < δ) (hd : 0 < D) (ht : δ < G*D) (hy : ‖u‖ ≤ D) (hf : Regular f G D)
    (hρ : 0 < ρ) (hσ : 0 < σ)
    (hg : ∀ i x, ‖x‖ ≤ D → Supports f D x (g i x))
    (hZ : ∀ i j, Measurable (Z i j))
    (hT : T = rounds (Fintype.card d) D G δ) (hb : b = size T D δ σ ρ)
    (h : ∀ i < T, History ν (Z i) b σ) :
    let L := trace (generate g Z b D G δ T) b D G δ
    (T:ℝ) ≤ 64*factor*(1+cost (Fintype.card d) ((G*D/δ)^2)) ∧
    (∀ ω, Bounded 0 T D (L ω) ∧ (L ω).length * b ≤ b * T) ∧
    MeasurableSet {ω | Success f u δ (L ω)} ∧
    1-ρ ≤ ν.real {ω | Success f u δ (L ω)} := by
  obtain ⟨hc,hl,hm,ha⟩ := accuracy hn hG hδ hd ht hy hf hρ hσ
    (measurable_generate hZ g b D G δ T) hZ hT hb
    (Filter.Eventually.of_forall (observed hg hT)) h
  exact ⟨hc,fun ω => ⟨hl ω,(Nat.mul_le_mul_right b (hl ω).1).trans_eq (Nat.mul_comm _ _)⟩,hm,ha⟩

end Feasibility.FreeBatch
