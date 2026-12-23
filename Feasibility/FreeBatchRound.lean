import Feasibility.FreeBatchSearch
import Feasibility.BatchAccuracy

/-!
Countable discretization makes the full transcript measurable even if the
center is selected by classical choice. Rounding is applied after averaging
the b samples. Its error uses a quarter of the target objective gap.
-/
noncomputable section
namespace Feasibility.FreeBatch
open Free Reductions Profile MeasureTheory TopologicalSpace Batch
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {D G δ ε : ℝ} {b : ℕ}

section Quantization
variable {X : Type*} [NormedAddCommGroup X] [SecondCountableTopology X]

def encode (ε : ℝ) (x : X) : ℕ :=
  if h : 0 < ε then
    Nat.find (Metric.denseRange_iff.mp (denseRange_denseSeq X) x ε h)
  else 0

theorem error (hε : 0 < ε) (x : X) :
    ‖denseSeq X (encode ε x) - x‖ ≤ ε := by
  rw [← dist_eq_norm, dist_comm, encode, dif_pos hε]
  exact (Nat.find_spec (Metric.denseRange_iff.mp (denseRange_denseSeq X) x ε hε)).le

theorem encoded {x : Ω → X} [MeasurableSpace X] [BorelSpace X]
    (hx : Measurable x) (ε : ℝ) : Measurable (fun ω => encode ε (x ω)) := by
  by_cases he : 0 < ε
  · simp only [encode,dif_pos he]
    apply measurable_find
    intro k
    exact measurableSet_lt (hx.dist measurable_const) measurable_const
  · simp only [encode,dif_neg he]
    exact measurable_const

end Quantization

/-- All predicates on the transcript are measurable. No topology or
measurable selection result on the space of potential states is needed. -/
theorem measurable_walk (codes : ℕ → Ω → ℕ) (hm : ∀ i, Measurable (codes i))
    (D : ℝ) (i k : ℕ) (P : Data d ι) (A : Transcript d → Prop) :
    MeasurableSet {ω | A (walk D (fun t => denseSeq (V d) (codes t ω)) i k P)} := by
  induction k generalizing i ι A with
  | zero =>
    simp only [walk]
    exact measurableSet_setOf.mpr measurable_const
  | succ k ih =>
    let q := unpack P.pick
    let a (j : ℕ) := action D q (denseSeq (V d) j)
    let L (j : ℕ) (ω : Ω) : Transcript d :=
      record D i q (if h : (⇑(a j)) = 0 then []
        else walk D (fun t => denseSeq (V d) (codes t ω)) (i+1) k (P.insert P.pick (⇑(a j)) h))
    have hj (j : ℕ) : MeasurableSet {ω | A (L j ω)} := by
      by_cases h : (⇑(a j)) = 0
      · simp only [L,dif_pos h]
        exact measurableSet_setOf.mpr measurable_const
      · simp only [L,dif_neg h]
        exact ih (i+1) (P.insert P.pick (⇑(a j)) h) (fun l => A (record D i q l))
    have he : {ω | A (walk D (fun t => denseSeq (V d) (codes t ω)) i (k+1) P)} =
        ⋃ j, (codes i ⁻¹' {j}) ∩ {ω | A (L j ω)} := by
      ext ω
      change A (L (codes i ω) ω) ↔ _
      simp
    rw [he]
    exact MeasurableSet.iUnion (fun j => ((hm i) (measurableSet_singleton j)).inter (hj j))

/-- The sample stream gives the vectors actually received, with arbitrary
padding at domain-only or unused times. -/
abbrev Stream (d : Type) (Ω : Type*) := ℕ → ℕ → Ω → V d

def mean (X : Stream d Ω) (b i : ℕ) (ω : Ω) := (b:ℝ)⁻¹ • partialSum (X i) b ω

def code (X : Stream d Ω) (b : ℕ) (D δ : ℝ) (i : ℕ) (ω : Ω) :=
  encode (δ/(8*D)) (mean X b i ω)

def reading (X : Stream d Ω) (b : ℕ) (D δ : ℝ) (ω : Ω) (i : ℕ) :=
  denseSeq (V d) (code X b D δ i ω)

def trace (X : Stream d Ω) (b : ℕ) (D G δ : ℝ) (ω : Ω) :=
  queries D G δ (reading X b D δ ω)

theorem measurable_trace {X : Stream d Ω} (hX : ∀ i j, Measurable (X i j))
    (b : ℕ) (D G δ : ℝ) (A : Transcript d → Prop) :
    MeasurableSet {ω | A (trace X b D G δ ω)} := by
  have hc (i : ℕ) : Measurable (code X b D δ i) :=
    encoded ((measurable_partialSum (hX i) b).const_smul (b:ℝ)⁻¹) _
  unfold trace queries
  dsimp only
  split
  · exact measurable_walk _ hc _ _ _ _ _
  · exact measurableSet_setOf.mpr measurable_const

omit [MeasurableSpace Ω] in
/-- The time-j query is fixed strictly before the first sample in batch j.
The two histories can have arbitrary different continuations. -/
theorem predictable {X Y : Stream d Ω} {ω ν : Ω} {j : ℕ}
    (h : ∀ i < j, ∀ k < b, X i k ω = Y i k ν) (x : V d) :
    (j,x) ∈ trace X b D G δ ω ↔ (j,x) ∈ trace Y b D G δ ν := by
  apply queries_past
  intro i hi
  have hs : partialSum (X i) b ω = partialSum (Y i) b ν :=
    Finset.sum_congr rfl fun k hk => h i hi k (Finset.mem_range.mp hk)
  simp only [reading,code,mean,hs]

end Feasibility.FreeBatch
