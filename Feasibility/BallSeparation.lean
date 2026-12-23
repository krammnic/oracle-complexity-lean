import Feasibility.Separation
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Separation query lower bound with *exactly* a closed ball

First run the nested threshold tests. Preserve every rejection. After
all tests pass, check actual membership in the ball. A query outside the
ball receives the first strictly valid normal from a countable dense
sequence, after normalization. This choice makes preimages of arbitrary
sets of replies Borel, even under the strong convention in Separation.Valid.
The proof-only charging function is unchanged.
-/

noncomputable section
namespace Feasibility.Separation.Ball
open Edges MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace Classical

variable {m S n : ℕ} {D Q r : ℝ}

def eligible (z : E n) (r : ℝ) (x : E n) (j : ℕ) :=
  ‖x-z‖ ≤ r ∨ r * ‖denseSeq (E n) j‖ < ⟪denseSeq (E n) j,z-x⟫

theorem exists_index (z : E n) (hr : 0 < r) (x : E n) : ∃ j, eligible z r x j := by
  by_cases hx : ‖x-z‖ ≤ r
  · exact ⟨0,Or.inl hx⟩
  let U := {a : E n | r * ‖a‖ < ⟪a,z-x⟫}
  have ho : IsOpen U := isOpen_lt (continuous_const.mul continuous_norm)
    (continuous_id.inner continuous_const)
  have he : z-x ∈ U := by
    change r * ‖z-x‖ < ⟪z-x,z-x⟫
    rw [real_inner_self_eq_norm_sq, sq, norm_sub_rev z x]
    exact mul_lt_mul_of_pos_right (lt_of_not_ge hx) (hr.trans (lt_of_not_ge hx))
  obtain ⟨j,hj⟩ := (denseRange_denseSeq (E n)).exists_mem_open ho ⟨_,he⟩
  exact ⟨j,Or.inr hj⟩

def index (z : E n) (hr : 0 < r) (x : E n) : ℕ := Nat.find (exists_index z hr x)

def direction (a : E n) := ‖a‖⁻¹ • a

def fallback (z : E n) (hr : 0 < r) (x : E n) : Option (E n) :=
  if ‖x-z‖ ≤ r then none else some (direction (denseSeq (E n) (index z hr x)))

theorem accepts (z : E n) (hr : 0 < r) (x : E n) :
    fallback z hr x = none ↔ ‖x-z‖ ≤ r := by simp [fallback]

theorem strict (z : E n) (hr : 0 < r) (x a : E n) (h : fallback z hr x = some a) :
    ‖a‖ = 1 ∧ ∀ y, ‖y-z‖ ≤ r → 0 < ⟪a,y-x⟫ := by
  unfold fallback at h
  split at h
  · contradiction
  next hx =>
    obtain rfl := Option.some.inj h
    let u := denseSeq (E n) (index z hr x)
    have hu : r * ‖u‖ < ⟪u,z-x⟫ := (Nat.find_spec (exists_index z hr x)).resolve_left hx
    have hn : 0 < ‖u‖ := by
      apply norm_pos_iff.mpr
      intro he
      simp [he] at hu
    change ‖direction u‖ = 1 ∧ _
    constructor
    · rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    · intro y hy
      change 0 < ⟪‖u‖⁻¹ • u,y-x⟫
      rw [real_inner_smul_left]
      apply mul_pos (inv_pos.mpr hn)
      have hh := (neg_le_abs _).trans ((abs_real_inner_le_norm u (y-z)).trans
        (mul_le_mul_of_nonneg_left hy hn.le))
      rw [inner_sub_right] at hu hh ⊢
      linarith only [hh,hu]

theorem fibers (z : E n) (hr : 0 < r) (U : Set (Option (E n))) :
    MeasurableSet[borel (E n)] (fallback z hr ⁻¹' U) := by
  letI : MeasurableSpace (E n) := borel (E n)
  letI : BorelSpace (E n) := ⟨rfl⟩
  have hb : MeasurableSet {x : E n | ‖x-z‖ ≤ r} :=
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hm (j : ℕ) : MeasurableSet {x | eligible z r x j} := by
    have hd : IsOpen {x : E n | r * ‖denseSeq (E n) j‖ < ⟪denseSeq (E n) j,z-x⟫} :=
      isOpen_lt continuous_const (continuous_const.inner (continuous_const.sub continuous_id))
    exact hb.union hd.measurableSet
  have hi : Measurable (index z hr) := measurable_find (exists_index z hr) hm
  let A := {x : E n | ‖x-z‖ ≤ r}
  let B := {j : ℕ | some (direction (denseSeq (E n) j)) ∈ U}
  have he : fallback z hr ⁻¹' U =
      (A ∩ {x | none ∈ U}) ∪ (Aᶜ ∩ (index z hr ⁻¹' B)) := by
    ext x
    simp only [Set.mem_preimage, fallback, Set.mem_union, Set.mem_inter_iff, A, B,
      Set.mem_compl_iff, Set.mem_setOf]
    split <;> simp [*]
  rw [he]
  have hc : MeasurableSet {x : E n | none ∈ U} := by
    by_cases h : none ∈ U <;> simp [h]
  exact (hb.inter hc).union (hb.compl.inter (hi (Set.to_countable B).measurableSet))

/-- A fixed oracle whose feasible set equals the ball. We even impose
strict separation and Borel fibers for arbitrary sets of answers. -/
structure Exact (z : E n) (r : ℝ) (o : E n → Option (E n)) : Prop where
  accept : ∀ x, o x = none ↔ ‖x-z‖ ≤ r
  reject : ∀ x a, o x = some a → ‖a‖ = 1 ∧ ∀ y, ‖y-z‖ ≤ r → 0 < ⟪a,y-x⟫
  measurable : ∀ U, MeasurableSet[borel (E n)] (o ⁻¹' U)

theorem Exact.region {z : E n} {o : E n → Option (E n)} (h : Exact z r o) :
    {x | o x = none} = Metric.closedBall z r := by
  ext x
  rw [Set.mem_setOf, h.accept, Metric.mem_closedBall, dist_eq_norm]

theorem Exact.valid {z : E n} {o : E n → Option (E n)} (h : Exact z r o)
    (hz : ‖z‖ ≤ D) : Valid D r o := by
  refine ⟨?_,⟨z,hz,fun x hx => (h.accept x).mpr hx⟩,?_,h.measurable⟩
  · rw [h.region]
    exact convex_closedBall _ _
  · intro x a hx
    obtain ⟨hu,hh⟩ := h.reject x a hx
    exact ⟨hu,fun y hy => (hh _ ((h.accept y).mp hy)).le⟩

variable {I : Type*} [LinearOrder I] [Fintype I]

def refined (T : Tests I (E n)) (c : World I → E n) (hr : 0 < r)
    (w : World I) (x : E n) :=
  if T.oracle w x = none then fallback (c w) hr x else T.oracle w x

/-- Only responses on a complete pass are refined. The earlier failed test
on a non-charged edge is a rejection at both endpoints. -/
theorem charging (T : Tests I (E n)) (c : World I → E n) (hr : 0 < r) :
    Charging (refined T c hr) T.charge := by
  constructor
  intro w i x h h'
  obtain ⟨a,ha,hb⟩ := T.charging.shared w i x h h'
  exact ⟨a,by simp [refined,ha],by simp [refined,hb]⟩

theorem exact_ball (T : Tests I (E n)) (c : World I → E n) (hr : 0 < r) (w : World I)
    (hb : ∀ x, ‖x-c w‖ ≤ r → x ∈ T.region w) :
    Exact (c w) r (refined T c hr w) := by
  constructor
  · intro x
    by_cases h : T.oracle w x = none
    · rw [refined, if_pos h, accepts]
    · have h' : ¬ ‖x-c w‖ ≤ r := fun hx => h ((T.accepts w x).mpr (hb x hx))
      rw [refined, if_neg h]
      exact iff_of_false h h'
  · intro x a ha
    rw [refined] at ha
    split at ha
    · exact strict (c w) hr x a ha
    · obtain ⟨hu,hh⟩ := T.separates _ _ _ ha
      exact ⟨hu,fun y hy => hh _ (hb _ hy)⟩
  · intro U
    letI : MeasurableSpace (E n) := borel (E n)
    letI : BorelSpace (E n) := ⟨rfl⟩
    have h : MeasurableSet {x | T.oracle w x = none} := T.fibers w {none}
    have he : refined T c hr w ⁻¹' U =
        ({x | T.oracle w x = none} ∩ (fallback (c w) hr ⁻¹' U)) ∪
        ({x | T.oracle w x = none}ᶜ ∩ (T.oracle w ⁻¹' U)) := by
      ext x
      simp only [Set.mem_preimage, refined, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_setOf]
      split <;> simp [*]
    rw [he]
    exact (h.inter (fibers _ _ _)).union (h.compl.inter (T.fibers w U))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p : Ω → Program (E n)} {allowed : E n → Prop}

/-- Only successful tapes need an integrable cost record. The success
and expected query conditions are imposed separately for each fixed map.
No correctness assumption on non-ball instances is needed. -/
def Solves (μ : Measure Ω) (p : Ω → Program (E n)) (allowed : E n → Prop) (r Q : ℝ) : Prop :=
  ∀ z, allowed z → ∀ o, Exact z r o → ∃ (A : Set Ω) (N : Ω → ℕ),
    MeasurableSet A ∧ Integrable (fun ω => (N ω : ℝ)) μ ∧ 2/3 ≤ μ.real A ∧
    (∫ ω, (N ω : ℝ) ∂μ) ≤ Q ∧ (∀ᵐ ω ∂μ, ω ∈ A → Wins o (p ω) [] (N ω))

omit [IsProbabilityMeasure μ] in
theorem of_general (hp : Separation.Solves μ p D r Q) : Solves μ p (fun z => ‖z‖ ≤ D) r Q :=
  fun _ hz _ ho => hp _ (ho.valid hz)

theorem count (T : Tests I (E n)) (c : World I → E n) (hr : 0 < r)
    (hc : ∀ w, allowed (c w)) (hb : ∀ w x, ‖x-c w‖ ≤ r → x ∈ T.region w)
    (hp : Solves μ p allowed r Q) : (Fintype.card I : ℝ) ≤ 6*(1+Q) := by
  choose A N hA hN hs hq hu using fun w : World I =>
    hp (c w) (hc w) (refined T c hr w) (exact_ball T c hr w (hb w))
  exact randomized (charging T c hr) (fun ω => follow (p ω)) A N Q hA hN hs hq
    (fun w => by
      filter_upwards [hu w] with ω ho
      exact fun ha => hit_of_wins [] (ho ha))

theorem finite_lower (hr : 0 < r) (hD : 0 ≤ D) (hm : m ≤ n)
    (hw : m * (r*4^S)^2 ≤ D^2) (hp : Solves μ p (fun z => ‖z‖ ≤ D) r Q) :
    (m:ℝ) * S ≤ 6 * (1 + Q) := by
  let e := Fin.castLEEmb hm
  have hc (w : Bits m S) : ‖center e r w‖ ≤ D :=
    (sq_le_sq₀ (norm_nonneg _) hD).mp ((center_sq e hr w).trans hw)
  have hh := count (tests e hr S) (center e r) hr hc (fun w x => ball e hr w x) hp
  simpa only [Idx, Fintype.card_lex, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, mul_comm (S:ℝ)] using hh

open Profile

/-- The separation row of Theorem 2.4 already holds on exact closed
balls with fixed strictly separating unit-direction oracles. -/
theorem query_lower (hn : 0 < n) (hr : 0 < r) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hp : Solves μ p (fun z => ‖z‖ ≤ D) r Q) :
    1 + cost n (D^2 / r^2) ≤ 193 * (1 + Q) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rcases le_total (D^2/r^2) 16 with h|h
  · linarith [coarse hn' (by positivity) h hQ]
  obtain ⟨m,S,hm,hw,hc⟩ := packing hn h
  have he : (m:ℝ) * (r*4^S)^2 ≤ D^2 := by
    rw [mul_pow, ← pow_mul, mul_comm S, pow_mul]
    norm_num
    linarith only [(le_div_iff₀ (by positivity : 0 < r^2)).mp hw]
  linarith only [hQ, hc, finite_lower hr hD hm he hp]

end Feasibility.Separation.Ball
