import Feasibility.Reductions

/-!
# An explicit short-profile method

These are the elementary fixed-length updates discussed in Section 5.
For separation and Lipschitz minimization they attain the rate of Table 1
in the regime v ≤ n. The algorithms below do not assume any potential
comparison or matrix invariant. They are separate from the Section 4
method. The query counts are bounds in an exact-real recurrence, not a
real-RAM analysis.
-/
noncomputable section
namespace Feasibility.Reductions.Iteration

open scoped RealInnerProductSpace
open Profile
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {D r G δ n B : ℝ} {a x y z q o : X} {f : X → ℝ} {S : Set X}

/-- Every rejected point pays r² in squared distance to the center. -/
theorem decrease (hr : 0 < r) (ha : ‖a‖ = 1)
    (hsep : ∀ u, ‖u - z‖ ≤ r → 0 ≤ ⟪a, u - q⟫) :
    ‖q + r • a - z‖^2 + r^2 ≤ ‖q - z‖^2 := by
  have hm := ball_margin hr.le ha hsep
  rw [norm_sub_rev (q + r • a) z, ← sub_sub, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm a _, norm_smul, ha, Real.norm_eq_abs,
    abs_of_pos hr, norm_sub_rev z q]
  linarith only [mul_le_mul_of_nonneg_left hm hr.le]

/-- At most one reply at each step. Membership is encoded as none. -/
def Valid (S : Set X) (O : ℕ → X → Option X) : Prop :=
  ∀ i q, (O i q = none ∧ q ∈ S) ∨
    ∃ a, O i q = some a ∧ ‖a‖ = 1 ∧ ∀ u ∈ S, 0 ≤ ⟪a, u - q⟫

/-- State components are the next point and a saved feasible point, if any.
Once membership has been reported, no further queries are made. -/
def search (O : ℕ → X → Option X) (r : ℝ) : ℕ → X × Option X
  | 0 => (0, none)
  | i+1 =>
    let s := search O r i
    match s.2 with
    | some _ => s
    | none =>
      match O i s.1 with
      | none => (s.1, some s.1)
      | some a => (s.1 + r • a, none)

variable {O : ℕ → X → Option X}

theorem search_invariant (hO : Valid S O) (hr : 0 < r) (N : ℕ) :
    (∃ u, (search O r N).2 = some u ∧ u ∈ S) ∨
    ((search O r N).2 = none ∧ ∀ z, (∀ u, ‖u - z‖ ≤ r → u ∈ S) →
      ‖(search O r N).1 - z‖^2 + N * r^2 ≤ ‖z‖^2) := by
  induction N with
  | zero => right; simp [search]
  | succ i ih =>
    rw [search]
    rcases ih with ⟨u, hu, hmem⟩ | ⟨hn, he⟩
    · left
      exact ⟨u, by simp only [hu], hmem⟩
    · simp only [hn]
      rcases hO i (search O r i).1 with ⟨ho, hmem⟩ | ⟨a, ho, ha, hsep⟩
      · left
        exact ⟨_, by simp only [ho], hmem⟩
      · right
        simp only [ho]
        refine ⟨trivial, ?_⟩
        intro z hball
        have h := decrease (q := (search O r i).1) (z := z) hr ha
          (fun u hu => hsep u (hball u hu))
        rw [Nat.cast_succ]
        linarith only [h, he z hball]

def budget (v : ℝ) : ℕ := ⌊v⌋₊ + 1

theorem budget_gt (v : ℝ) : v < (budget v : ℝ) := by
  rw [budget, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one v

theorem budget_le {v : ℝ} (hv : 0 ≤ v) : (budget v : ℝ) ≤ v + 1 := by
  rw [budget, Nat.cast_add, Nat.cast_one]
  exact add_le_add_right (Nat.floor_le hv) 1

/-- Correct output for every D and r, and a table-rate count for v ≤ n. -/
theorem separation (hO : Valid S O) (hr : 0 < r) (D : ℝ) :
    let N := budget (D^2/r^2)
    ((∃ u, (search O r N).2 = some u ∧ u ∈ S) ∨
      ((search O r N).2 = none ∧ ¬ ∃ z, ‖z‖ ≤ D ∧ ∀ u, ‖u-z‖ ≤ r → u ∈ S)) ∧
    ∀ n : ℝ, 0 < n → D^2/r^2 ≤ n → (N : ℝ) ≤ 1 + 2 * cost n (D^2/r^2) := by
  let N := budget (D^2/r^2)
  constructor
  · rcases search_invariant hO hr N with h | ⟨hn, he⟩
    · exact Or.inl h
    · refine Or.inr ⟨hn, ?_⟩
      rintro ⟨z, hz, hball⟩
      have hh := (div_lt_iff₀ (by positivity : 0 < r^2)).mp (budget_gt (D^2 / r^2))
      change D^2 < (N : ℝ) * r^2 at hh
      linarith only [he z hball, sq_nonneg ‖(search O r N).1 - z‖,
        pow_le_pow_left₀ (norm_nonneg _) hz 2, hh]
  · intro n hn hv
    linarith only [budget_le (by positivity : 0 ≤ D^2/r^2), (small hn (by positivity) hv).1]

/-- The state stores the current trial, the best legal input and its
saved function value. The counter records objective calls, including
the one initial evaluation. -/
structure State (X : Type*) where
  q : X
  best : X
  value : ℝ
  calls : ℕ

abbrev Oracle (X : Type*) := ℕ → X → ℝ × X

def Exact (f : X → ℝ) (D : ℝ) (F : Oracle X) : Prop :=
  ∀ i q, ‖q‖ ≤ D → (F i q).1 = f q ∧ Supports f D q (F i q).2

def step (F : Oracle X) (D r : ℝ) (s : State X) : State X :=
  if ‖s.q‖ ≤ D then
    let response := F s.calls s.q
    let next := s.q + r • inward response.2
    if response.1 ≤ s.value then ⟨next, s.q, response.1, s.calls+1⟩
    else ⟨next, s.best, s.value, s.calls+1⟩
  else ⟨s.q + r • inward s.q, s.best, s.value, s.calls⟩

def minimize (F : Oracle X) (D r : ℝ) (o : X) : ℕ → State X
  | 0 => ⟨o, o, (F 0 o).1, 1⟩
  | i+1 => step F D r (minimize F D r o i)

variable {F : Oracle X}

/-- Only in-domain points are queried. The old best value cannot rise.
Every step either obtains a point of the requested accuracy or shortens
the distance to the inset ball's center. -/
theorem step_spec (hF : Exact f D F) (hr : 0 < r)
    (hball : ∀ u, ‖u-z‖ ≤ r → ‖u‖ ≤ D ∧ f u - f y ≤ δ)
    (s : State X) (hb : ‖s.best‖ ≤ D) (hv : s.value = f s.best) :
    let t := step F D r s
    ‖t.best‖ ≤ D ∧ t.value = f t.best ∧ t.calls ≤ s.calls + 1 ∧
      t.value ≤ s.value ∧ (δ < t.value - f y → ‖t.q-z‖^2 + r^2 ≤ ‖s.q-z‖^2) := by
  have hz : ‖z-z‖ ≤ r := by simpa only [sub_self, norm_zero] using hr.le
  by_cases hq : ‖s.q‖ ≤ D
  · obtain ⟨he, hg⟩ := hF s.calls s.q hq
    have hm (hbad : δ < f s.q - f y) :
        ‖s.q + r • inward (F s.calls s.q).2 - z‖^2 + r^2 ≤ ‖s.q - z‖^2 := by
      have h (u : X) (hu : ‖u-z‖ ≤ r) := inside_cut (hball u hu).1 hg
        (by linarith only [hbad, (hball u hu).2] : f u < f s.q)
      exact decrease hr (h z hz).1 (fun u hu => (h u hu).2)
    by_cases hle : (F s.calls s.q).1 ≤ s.value
    · simp only [step, if_pos hq, if_pos hle]
      exact ⟨hq, he, le_rfl, hle, fun hbad => hm (by rwa [← he])⟩
    · simp only [step, if_pos hq, if_neg hle]
      exact ⟨hb, hv, le_rfl, le_rfl, fun hbad =>
        hm (by linarith only [hbad, he, lt_of_not_ge hle])⟩
  · simp only [step, if_neg hq]
    have h (u : X) (hu : ‖u-z‖ ≤ r) := outside_cut (lt_of_not_ge hq) (hball u hu).1
    exact ⟨hb, hv, Nat.le_succ _, le_rfl, fun _ =>
      decrease hr (h z hz).1 (fun u hu => (h u hu).2)⟩

theorem minimize_invariant (hF : Exact f D F) (hr : 0 < r)
    (hball : ∀ u, ‖u-z‖ ≤ r → ‖u‖ ≤ D ∧ f u - f y ≤ δ)
    (ho : ‖o‖ ≤ D) (N : ℕ) :
    let s := minimize F D r o N
    ‖s.best‖ ≤ D ∧ s.value = f s.best ∧ s.calls ≤ N+1 ∧
      (δ < s.value - f y → ‖s.q-z‖^2 + N*r^2 ≤ ‖o-z‖^2) := by
  induction N with
  | zero =>
    exact ⟨ho, (hF 0 o ho).1, le_rfl, fun _ => by simp [minimize]⟩
  | succ k ih =>
    obtain ⟨hb, hv, hc, he⟩ := ih
    obtain ⟨hb', hv', hc', hle, hde⟩ := step_spec hF hr hball _ hb hv
    rw [minimize]
    refine ⟨hb', hv', hc'.trans (Nat.succ_le_succ hc), ?_⟩
    intro hbad
    have hh := he (hbad.trans_le (sub_le_sub_right hle _))
    rw [Nat.cast_succ]
    linarith only [hh, hde hbad]

/-- From a legal starting point and a known bound on the distance to
the center, the recurrence returns a legal accurate query and reports
at most ⌊B²/r²⌋ + 2 calls. -/
theorem minimize_ball (hF : Exact f D F) (hr : 0 < r)
    (hball : ∀ u, ‖u-z‖ ≤ r → ‖u‖ ≤ D ∧ f u - f y ≤ δ)
    (ho : ‖o‖ ≤ D) (hb : ‖o-z‖ ≤ B) :
    let s := minimize F D r o (budget (B^2/r^2))
    ‖s.best‖ ≤ D ∧ f s.best - f y ≤ δ ∧ (s.calls : ℝ) ≤ B^2/r^2 + 2 := by
  let N := budget (B^2/r^2)
  obtain ⟨hbest, hv, hc, he⟩ := minimize_invariant hF hr hball ho N
  refine ⟨hbest, ?_, ?_⟩
  · rw [← hv]
    by_contra! hbad
    have h := (div_lt_iff₀ (by positivity : 0 < r^2)).mp (budget_gt (B^2/r^2))
    change B^2 < (N : ℝ) * r^2 at h
    linarith only [he hbad, sq_nonneg ‖(minimize F D r o N).q-z‖, h,
      pow_le_pow_left₀ (norm_nonneg _) hb 2]
  · have h : ((minimize F D r o N).calls : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hc
    have hN : (N : ℝ) ≤ B^2/r^2 + 1 := budget_le (by positivity)
    linarith only [h, hN]

/-- No run assumptions. For v=(GD/δ)² ≤ n the number of objective calls
is at most 2+8 C_n(v). A larger tolerance is handled by zero_accurate. -/
theorem lipschitz (hF : Exact f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hG : 0 < G) (hδ : 0 < δ) (ht : δ < G*D) :
    let r := δ/(2*G)
    let s := minimize F D r 0 (budget (D^2/r^2))
    ‖s.best‖ ≤ D ∧ f s.best - f y ≤ δ ∧
    ∀ n : ℝ, 0 < n → (G*D/δ)^2 ≤ n →
      (s.calls : ℝ) ≤ 2 + 8 * cost n ((G*D/δ)^2) := by
  obtain ⟨hb, hball⟩ := near_optimal_ball hy hG hδ ht hf
  have ho : ‖(0 : X)‖ ≤ D := by rw [norm_zero]; exact (norm_nonneg _).trans hy
  have hdist : ‖(0 : X) - (1-δ/(2*G)/D) • y‖ ≤ D := by
    rwa [zero_sub, norm_neg]
  obtain ⟨hbest, hv, hc⟩ := minimize_ball hF (by positivity) hball ho hdist
  refine ⟨hbest, hv, ?_⟩
  intro n hn hle
  have he : D^2/(δ/(2*G))^2 = 4*(G*D/δ)^2 := by field_simp; ring
  linarith only [he, hc, (small hn (sq_nonneg _) hle).1]

end Feasibility.Reductions.Iteration
