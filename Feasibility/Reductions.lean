import Feasibility.Determinant
import Feasibility.Smooth
import Feasibility.Profile

/-!
# Separation and Lipschitz minimization (Appendix C.1)

The first part constructs the cuts and the comparison ball in a real
inner product space. The second part bounds the actual finite sum of
normalized squared row lengths and proves the iteration cutoff. The run
theorems assume local potential gains and a comparison at the endpoint.
These obligations are distinct from the task-specific reductions.
-/

noncomputable section
namespace Feasibility.Reductions

open scoped RealInnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {D r G δ n C α lam : ℝ} {a x y q g : X} {f : X → ℝ} {S : Set X}

omit [InnerProductSpace ℝ X] in
/-- A feasible center at distance at most D forces the origin into
the set whenever D ≤ r. Thus one membership test suffices in this case. -/
theorem zero_mem (hD : D ≤ r) (hx : ‖x‖ ≤ D)
    (hball : ∀ z, ‖z - x‖ ≤ r → z ∈ S) : (0 : X) ∈ S := by
  apply hball
  simpa only [zero_sub, norm_neg] using hx.trans hD

/-- A unit separator for the entire ball yields a margin at its center. -/
theorem ball_margin (hr : 0 ≤ r) (ha : ‖a‖ = 1)
    (hsep : ∀ z, ‖z - x‖ ≤ r → 0 ≤ ⟪a, z - q⟫) :
    r ≤ ⟪a, x - q⟫ := by
  have hb : ‖x - r • a - x‖ ≤ r := by
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, ha,
      Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
  have h := hsep _ hb
  rw [sub_right_comm, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ha] at h
  linarith only [h]

/-- Lipschitz regularity, required only on the closed domain. -/
def Regular (f : X → ℝ) (G D : ℝ) : Prop :=
  ∀ u v, ‖u‖ ≤ D → ‖v‖ ≤ D → f u - f v ≤ G * ‖u - v‖

omit [InnerProductSpace ℝ X] in
theorem zero_accurate (hy : ‖y‖ ≤ D) (hG : 0 ≤ G)
    (hf : Regular f G D) (ht : G * D ≤ δ) : f 0 - f y ≤ δ := by
  have hD := (norm_nonneg _).trans hy
  have h := hf 0 y (by simpa only [norm_zero] using hD) hy
  rw [zero_sub, norm_neg] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hy hG).trans ht)

/-- Moving a distance at most r toward the origin leaves room for a
closed r-ball. Its every point is within 2r of the old point. -/
theorem inset_ball (hy : ‖y‖ ≤ D) (hD : 0 < D) (hr : 0 ≤ r) (hrD : r ≤ D) :
    let b := (1 - r / D) • y
    ‖b‖ ≤ D - r ∧ ‖y - b‖ ≤ r ∧
    ∀ z, ‖z - b‖ ≤ r → ‖z‖ ≤ D ∧ ‖z - y‖ ≤ 2*r := by
  let b := (1 - r / D) • y
  have ht : 0 ≤ r / D := div_nonneg hr hD.le
  have hu := sub_nonneg.mpr ((div_le_one hD).mpr hrD)
  have he := div_mul_cancel₀ r hD.ne'
  have hb : ‖b‖ ≤ D - r := by
    unfold b
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
    linarith only [he, mul_le_mul_of_nonneg_left hy hu]
  have hyb : ‖y - b‖ ≤ r := by
    unfold b
    rw [sub_smul, one_smul, sub_sub_cancel, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left hy ht).trans_eq he
  refine ⟨hb, hyb, ?_⟩
  intro z hz
  change ‖z - b‖ ≤ r at hz
  constructor
  · have h := norm_add_le (z - b) b
    rw [sub_add_cancel] at h
    linarith only [h, hz, hb]
  · have h := norm_sub_le (z - b) (y - b)
    rw [sub_sub_sub_cancel_right] at h
    linarith only [h, hz, hyb]

theorem near_optimal_ball (hy : ‖y‖ ≤ D) (hG : 0 < G)
    (hδ : 0 < δ) (ht : δ < G * D) (hf : Regular f G D) :
    let b := (1 - (δ / (2 * G)) / D) • y
    ‖b‖ ≤ D ∧ ∀ z, ‖z - b‖ ≤ δ / (2*G) → ‖z‖ ≤ D ∧ f z - f y ≤ δ := by
  have hD : 0 < D := pos_of_mul_pos_right (hδ.trans ht) hG.le
  have hr : 0 < δ / (2 * G) := by positivity
  have hrD : δ / (2 * G) ≤ D := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * G)).mpr
    linarith only [ht, hδ]
  obtain ⟨hb, _, hball⟩ := inset_ball hy hD hr.le hrD
  refine ⟨hb.trans (sub_le_self _ hr.le), ?_⟩
  intro z hz
  obtain ⟨hzD, hzy⟩ := hball z hz
  refine ⟨hzD, (hf z y hzD hy).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hzy hG.le).trans_eq ?_
  field_simp
  ring

/-- Inward normal for either a domain rejection or a subgradient cut. -/
def inward (v : X) : X := -(‖v‖⁻¹ • v)

theorem inward_unit (hg : g ≠ 0) : ‖inward g‖ = 1 := by
  rw [inward, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hg)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

theorem inward_preserves {z : X} (h : ⟪g, z - q⟫ ≤ 0) :
    0 ≤ ⟪inward g, z - q⟫ := by
  rw [inward, inner_neg_left, real_inner_smul_left]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

/-- No objective call is needed outside the domain. -/
theorem outside_cut (hq : D < ‖q‖) (hy : ‖y‖ ≤ D) :
    ‖inward q‖ = 1 ∧ 0 ≤ ⟪inward q, y - q⟫ := by
  have hp := lt_of_le_of_lt ((norm_nonneg _).trans hy) hq
  refine ⟨inward_unit (norm_pos_iff.mp hp), inward_preserves ?_⟩
  rw [inner_sub_right, real_inner_self_eq_norm_sq, sq]
  exact sub_nonpos.mpr ((real_inner_le_norm q y).trans
    (mul_le_mul_of_nonneg_left (hy.trans hq.le) hp.le))

/-- The subgradient is relative to the closed domain, including the boundary. -/
def Supports (f : X → ℝ) (D : ℝ) (q g : X) : Prop :=
  ∀ z, ‖z‖ ≤ D → f q + ⟪g, z - q⟫ ≤ f z

theorem zero_gradient (hy : ‖y‖ ≤ D) (hg : Supports f D q 0) :
    f q ≤ f y := by simpa using hg y hy

/-- If the candidate is worse than z, the cut is defined and preserves z.
No upper bound on the boundary subgradient is used. -/
theorem inside_cut (hy : ‖y‖ ≤ D) (hg : Supports f D q g) (hq : f y < f q) :
    ‖inward g‖ = 1 ∧ 0 ≤ ⟪inward g, y - q⟫ := by
  have hne : g ≠ 0 := by
    intro he
    subst g
    exact not_le_of_gt hq (zero_gradient hy hg)
  refine ⟨inward_unit hne, inward_preserves ?_⟩
  linarith only [hg y hy, hq]

/-- Each inserted row records either a domain cut or a subgradient reply. -/
def TaskRow (f : X → ℝ) (D : ℝ) (q a : X) : Prop :=
  (D < ‖q‖ ∧ a = inward q) ∨
    (‖q‖ ≤ D ∧ ∃ g, Supports f D q g ∧ a = inward g)

theorem task_row_preserves (hrow : TaskRow f D q a)
    (hbad : ‖q‖ ≤ D → δ < f q - f y)
    (hz : ‖x‖ ≤ D) (hgood : f x - f y ≤ δ) :
    ‖a‖ = 1 ∧ 0 ≤ ⟪a, x - q⟫ := by
  rcases hrow with ⟨hq, rfl⟩ | ⟨hq, g, hg, rfl⟩
  · exact outside_cut hq hz
  · exact inside_cut hz hg (by linarith only [hbad hq, hgood])

section Accounting

open Profile

/-- The ridge term uses the harmonic lower bound on the profile. -/
theorem ridge_cost (hn : 0 < n) (hr : 0 < r) (hC : 0 ≤ C)
    (hl : lam = C / (D^2/n + r^2)) :
    lam * D^2 ≤ C * cost n (D^2/r^2) := by
  have hd : 0 < D^2/n + r^2 := by positivity
  have hb : 0 < n + D^2/r^2 := by positivity
  have he : lam * D^2 = C * (n * (D^2/r^2)/(n+D^2/r^2)) := by
    rw [hl]
    field_simp
    ring
  exact he.trans_le (mul_le_mul_of_nonneg_left (sandwich hn (by positivity)).1 hC)

variable {ι : Type*} [Fintype ι]

omit [InnerProductSpace ℝ X] in
/-- Each unit row of slack ≥ r contributes at most 1/(λ r²). -/
theorem trace_cost (s : ι → ℝ) (A : ι → X) (hr : 0 < r) (hlam : 0 < lam)
    (ha : ∀ i, ‖A i‖ = 1) (hs : ∀ i, r ≤ s i) :
    (∑ i, ‖A i‖^2 / (s i ^ 2 * lam)) ≤ (Fintype.card ι : ℝ) * (1 / (r^2 * lam)) := by
  have h (i : ι) : ‖A i‖^2 / (s i ^ 2 * lam) ≤ 1 / (r^2 * lam) := by
    rw [ha i, one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (hs i) _) hlam.le)
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- The normalized log term costs one profile plus a linear charge. -/
theorem log_cost {p T W : ℝ} (hn : 0 < n) (hr : 0 < r) (hC : 0 < C)
    (hl : lam = C / (D^2/n + r^2)) (hp : 0 ≤ p) (hT : p ≤ T) (hW : 0 ≤ W)
    (htr : W ≤ p * (1 / (r^2 * lam))) :
    n * Real.log (1 + W/n) ≤ cost n (D^2/r^2) + T/C := by
  have hd : 0 < D^2/n + r^2 := by positivity
  have he : p * (1 / (r^2 * lam)) / n = p / (C*n) * (1+(D^2/r^2)/n) := by
    rw [hl]
    field_simp
    ring
  have hb := div_le_div_of_nonneg_right htr hn.le
  rw [he] at hb
  have hv : 0 ≤ (D^2/r^2)/n := by positivity
  have hh := Smooth.charge (u := p/(C*n)) (v := 1+(D^2/r^2)/n) (a := 1+W/n)
    (by positivity) (by linarith only [hv]) (by positivity)
    (by linarith only [hb, hv])
  have hid : n * (p/(C*n)) = p/C := by field_simp; ring
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hh hn.le, hid,
    div_le_div_of_nonneg_right hT hC.le]

theorem cutoff {T : ℝ} (hn : 0 < n) (hr : 0 < r) (hC : 1 ≤ C)
    (hα : α = 10 / C)
    (hb : α * T ≤ C * cost n (D^2/r^2) / 2 + (cost n (D^2/r^2) + T/C) / 2 + 1) :
    T < 100*C/α * (1 + cost n (D^2/r^2)) := by
  have hCp : 0 < C := by linarith
  have hαp : 0 < α := by rw [hα]; positivity
  have hv : 0 ≤ cost n (D^2/r^2) := by
    exact le_trans (by positivity) (sandwich hn (by positivity)).1
  have hv' := le_mul_of_one_le_left hv hC
  have h1 : α*T = 10*(T/C) := by rw [hα]; ring
  have h2 : α * (100*C/α * (1 + cost n (D^2/r^2))) =
      100*C * (1 + cost n (D^2/r^2)) := by field_simp
  apply lt_of_mul_lt_mul_left _ hαp.le
  rw [h2]
  linarith only [hb, h1, hC, hv, hv']

theorem gain_sum {N : ℕ} (P : ℕ → ℝ) (hp : 0 ≤ P 0)
    (hstep : ∀ j < N, P j + α ≤ P (j+1)) : α * N ≤ P N := by
  induction N with
  | zero => simpa only [Nat.cast_zero, mul_zero] using hp
  | succ k ih =>
    have h := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    rw [Nat.cast_succ]
    linarith only [h, hstep k (Nat.lt_succ_self k)]

/-- Conversion from the separation radius to the Lipschitz profile. -/
theorem profile_four (hn : 0 < n) (G : ℝ) (hδ : 0 < δ) (D : ℝ) :
    cost n (D^2 / (δ/(2*G))^2) ≤ 4 * cost n ((G*D/δ)^2) := by
  let v := (G*D/δ)^2 / n
  have hv : 0 ≤ v := by unfold v; positivity
  have he : D^2 / (δ/(2*G))^2 / n = 4*v := by unfold v; field_simp; ring
  have h : 1 + 4*v ≤ (1 + v)^4 := by
    linarith only [show 0 ≤ v^2 by positivity, show 0 ≤ v^3 by positivity,
      show 0 ≤ v^4 by positivity]
  have hh := Real.log_le_log (by positivity : 0 < 1 + 4*v) h
  rw [Real.log_pow] at hh
  norm_num at hh
  unfold cost
  rw [he]
  change n * Real.log (1 + 4*v) ≤ 4 * (n * Real.log (1 + v))
  linarith only [mul_le_mul_of_nonneg_left hh hn.le]

end Accounting

section Runs

open Profile Determinant

variable {d ι κ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]
variable {N : ℕ} {o : EuclideanSpace ℝ d}

/-- Input to the task reductions. The κ rows are all insertions and
the ι rows are the active subset at the end. In particular, the endpoint
hypothesis tests *all* old insertion inequalities, including deleted rows.
Its matrix is the actual regularized Gram matrix. We allow centering error
up to one. The local progress and comparison bounds remain obligations
of a cutting-plane implementation. -/
structure Run (o : EuclideanSpace ℝ d) (D r C α : ℝ) (N : ℕ) (ι κ : Type*)
    [Fintype ι] [Fintype κ] where
  q : κ → EuclideanSpace ℝ d
  a : κ → EuclideanSpace ℝ d
  ρ : κ → ℝ
  active : ι ↪ κ
  count : Fintype.card κ ≤ N
  positive : ∀ i, 0 < ρ i
  potential : ℕ → ℝ
  start : 0 ≤ potential 0
  gains : ∀ j < N, potential j + α ≤ potential (j+1)
  endpoint : ∀ z, ‖z - o‖ ≤ D → (∀ i, 0 ≤ ⟪a i, z - q i⟫) →
    let l := C / (D^2/(Fintype.card d : ℝ) + r^2)
    let s := fun i => ρ (active i) + ⟪a (active i), z - q (active i)⟫
    potential N ≤ l * ‖z - o‖^2 / 2 +
      Real.log ((gram (fun _ => l) (rows s (a ∘ active))).det /
        l ^ (Fintype.card d)) / 2 + 1

/-- A ball preserved by the supporting halfspaces constrains the length
of any nonterminal history. The bound counts edits, including deletions
and reference changes. -/
theorem Run.short (R : Run o D r C α N ι κ) (hn : 0 < (Fintype.card d : ℝ))
    (hr : 0 < r) (hC : 1 ≤ C) (hα : α = 10 / C)
    (z : EuclideanSpace ℝ d) (hz : ‖z - o‖ ≤ D)
    (ha : ∀ i, ‖R.a i‖ = 1)
    (hsep : ∀ i u, ‖u - z‖ ≤ r → 0 ≤ ⟪R.a i, u - R.q i⟫) :
    (N : ℝ) < 100*C/α * (1 + cost (Fintype.card d) (D^2/r^2)) := by
  let l := C / (D^2/(Fintype.card d : ℝ) + r^2)
  let A := R.a ∘ R.active
  let s := fun i => R.ρ (R.active i) + ⟪R.a (R.active i), z - R.q (R.active i)⟫
  have hp : 0 < C := by linarith
  have hl : 0 < l := by unfold l; positivity
  have hm (i : κ) := ball_margin hr.le (ha i) (hsep i)
  have hs : ∀ i, r ≤ s i := fun i => (hm (R.active i)).trans
    (le_add_of_nonneg_left (R.positive _).le)
  have hcount : Fintype.card ι ≤ N := (Fintype.card_le_of_injective
    R.active R.active.injective).trans R.count
  have htr := trace_cost s A hr hl (fun i => ha (R.active i)) hs
  have hw : 0 ≤ ∑ i, ‖A i‖^2 / (s i ^ 2 * l) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hlog := (separation_bound s A hn hl).trans
    (log_cost (D := D) hn hr hp rfl (by positivity) (by exact_mod_cast hcount :
      (Fintype.card ι : ℝ) ≤ N) hw htr)
  have hrad := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hl.le).trans
    (ridge_cost hn hr hp.le rfl)
  have hend := R.endpoint z hz (fun i => hr.le.trans (hm i))
  have hg := gain_sum R.potential R.start R.gains
  apply cutoff hn hr hC hα
  exact hg.trans (hend.trans (add_le_add_right
    (add_le_add (div_le_div_of_nonneg_right hrad (by norm_num : (0 : ℝ) ≤ 2))
      (div_le_div_of_nonneg_right hlog (by norm_num : (0 : ℝ) ≤ 2))) 1))

/-- If the budget is exhausted with only valid separating directions,
no center of a feasible r-ball lies within the specified search radius. -/
theorem Run.no_ball (R : Run o D r C α N ι κ) (hn : 0 < (Fintype.card d : ℝ))
    (hr : 0 < r) (hC : 1 ≤ C) (hα : α = 10 / C)
    {S : Set (EuclideanSpace ℝ d)}
    (hrows : ∀ i, ‖R.a i‖ = 1 ∧ ∀ z ∈ S, 0 ≤ ⟪R.a i, z - R.q i⟫)
    (hcount : 100*C/α * (1 + cost (Fintype.card d) (D^2/r^2)) ≤ N) :
    ¬ ∃ x, ‖x - o‖ ≤ D ∧ ∀ z, ‖z - x‖ ≤ r → z ∈ S := by
  rintro ⟨x, hx, hball⟩
  exact (not_lt_of_ge hcount) (R.short hn hr hC hα x hx
    (fun i => (hrows i).1) (fun i z hz => (hrows i).2 z (hball z hz)))

variable {f : EuclideanSpace ℝ d → ℝ} {y : EuclideanSpace ℝ d} {B : ℝ}

/-- The domain is fixed while the starting point and localization radius
may change. This supports restarts. A completed history of the stated
length contains a successful in-domain query, even if some of the rows
were later deleted. -/
theorem Run.good_query (R : Run o B (δ/(2*G)) C α N ι κ)
    (hn : 0 < (Fintype.card d : ℝ)) (hC : 1 ≤ C) (hα : α = 10 / C)
    (hG : 0 < G) (hδ : 0 < δ) (ht : δ < G*D) (hy : ‖y‖ ≤ D)
    (hf : Regular f G D) (hrows : ∀ i, TaskRow f D (R.q i) (R.a i))
    (hb : ‖(1 - δ/(2*G)/D) • y - o‖ ≤ B)
    (hcount : 100*C/α * (1 + cost (Fintype.card d) (B^2/(δ/(2*G))^2)) ≤ N) :
    ∃ i, ‖R.q i‖ ≤ D ∧ f (R.q i) - f y ≤ δ := by
  by_contra! hbad
  let b := (1 - δ/(2*G)/D) • y
  have hu := near_optimal_ball hy hG hδ ht hf
  have hpres (i : κ) (z : EuclideanSpace ℝ d) (hz : ‖z - b‖ ≤ δ/(2*G)) :=
    task_row_preserves (hrows i) (hbad i) (hu.2 z hz).1 (hu.2 z hz).2
  have hr : 0 < δ/(2*G) := by positivity
  have hz : ‖b - b‖ ≤ δ/(2*G) := by simpa only [sub_self, norm_zero] using hr.le
  exact (not_lt_of_ge hcount) (R.short hn hr hC hα b hb
    (fun i => (hpres i b hz).1) (fun i z ht' => (hpres i z ht').2))

/-- The factor 4 from the inner ball is absorbed in the profile.
Substituting a minimizer for y yields the claimed objective tolerance. -/
theorem Run.lipschitz (R : Run (0 : EuclideanSpace ℝ d) D (δ/(2*G)) C α N ι κ)
    (hn : 0 < (Fintype.card d : ℝ)) (hC : 1 ≤ C) (hα : α = 10 / C)
    (hG : 0 < G) (hδ : 0 < δ) (ht : δ < G*D) (hy : ‖y‖ ≤ D)
    (hf : Regular f G D) (hrows : ∀ i, TaskRow f D (R.q i) (R.a i))
    (hcount : 400*C/α * (1 + cost (Fintype.card d) ((G*D/δ)^2)) ≤ N) :
    ∃ i, ‖R.q i‖ ≤ D ∧ f (R.q i) - f y ≤ δ := by
  refine R.good_query hn hC hα hG hδ ht hy hf hrows ?_ ?_
  · rw [sub_zero]
    exact (near_optimal_ball hy hG hδ ht hf).1
  · have hp : 0 < C := by linarith
    have ha : 0 < α := by rw [hα]; positivity
    have he : 400*C/α = 100*C/α * 4 := by ring
    rw [he, mul_assoc] at hcount
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 100*C/α)) hcount
    linarith only [profile_four hn G hδ D]

end Runs

end Feasibility.Reductions
