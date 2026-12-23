import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perspective extension for the comparison with Braun, Guzmán and Pokutta

The domain is an arbitrary real normed space. For the cube take the usual
function space `Fin m → ℝ` with its sup norm. Only values and supporting
slopes on the radius-`R` ball are used, even though `g` has a total type.
The supported-ball hypothesis includes availability of a bounded slope at
each boundary point. The transfer is analytic and assumes this oracle.
-/

noncomputable section
namespace Feasibility.Perspective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R : ℝ} {g : E → ℝ} {x y z : E}

/-- A bounded-support oracle on the ball. -/
def Supported (R : ℝ) (g : E → ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ R → ∃ p : E →L[ℝ] ℝ, ‖p‖ ≤ 1 ∧
    ∀ w, ‖w‖ ≤ R → g z + p (w - z) ≤ g w

def scale (R : ℝ) (x : E) : ℝ := max 1 (‖x‖ / R)

def project (R : ℝ) (x : E) : E := (scale R x)⁻¹ • x

def extend (R : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  scale R x * (g (project R x) - g 0 + 2 * R)

omit [NormedSpace ℝ E] in
theorem one_le_scale (R : ℝ) (x : E) : 1 ≤ scale R x := le_max_left _ _

omit [NormedSpace ℝ E] in
theorem scale_pos (R : ℝ) (x : E) : 0 < scale R x :=
  lt_of_lt_of_le zero_lt_one (one_le_scale R x)

theorem project_mem (hR : 0 < R) (x : E) : ‖project R x‖ ≤ R := by
  have ht := scale_pos R x
  have h : ‖x‖ / R ≤ scale R x := le_max_right _ _
  rw [project, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
    inv_mul_le_iff₀ ht]
  exact (div_le_iff₀ hR).mp h

theorem extend_eq (hR : 0 < R) (hx : ‖x‖ ≤ R) :
    extend R g x = g x - g 0 + 2 * R := by
  have ht : scale R x = 1 := max_eq_left ((div_le_iff₀ hR).mpr (by simpa using hx))
  simp [extend, project, ht]

theorem apply_le (p : E →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1) (x : E) : p x ≤ ‖x‖ := by
  calc
    p x ≤ ‖p x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖p‖ * ‖x‖ := p.le_opNorm x
    _ ≤ ‖x‖ := by simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg x)

theorem Supported.lower (hg : Supported R g) (hR : 0 < R) (hz : ‖z‖ ≤ R) :
    g 0 - R ≤ g z := by
  obtain ⟨p, hp, hs⟩ := hg 0 (by simpa using hR.le)
  have h := hs z hz
  have h' := apply_le p hp (-z)
  rw [sub_zero] at h
  rw [map_neg, norm_neg] at h'
  linarith

theorem gap_transfer (hg : Supported R g) (hR : 0 < R) (x : E) (hy : ‖y‖ ≤ R) :
    g (project R x) - g y ≤ extend R g x - extend R g y := by
  rw [extend_eq hR hy, extend]
  have h := hg.lower hR (project_mem hR x)
  have h' : 0 ≤ g (project R x) - g 0 + 2 * R := by linarith
  linarith [mul_le_mul_of_nonneg_right (one_le_scale R x) h']

def intercept (R : ℝ) (g : E → ℝ) (z : E) (p : E →L[ℝ] ℝ) :=
  g z - g 0 + 2 * R - p z

theorem intercept_bounds (hg : Supported R g) (hR : 0 < R) (hz : ‖z‖ ≤ R)
    (p : E →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1)
    (hs : ∀ w, ‖w‖ ≤ R → g z + p (w - z) ≤ g w) :
    0 ≤ intercept R g z p ∧ intercept R g z p ≤ 2 * R := by
  have h := hs 0 (by simpa using hR.le)
  rw [zero_sub, map_neg] at h
  unfold intercept
  constructor
  · linarith [hg.lower hR hz, apply_le p hp z]
  · linarith

theorem scale_apply_project (R : ℝ) (p : E →L[ℝ] ℝ) (x : E) :
    scale R x * p (project R x) = p x := by
  rw [project, map_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (scale_pos R x).ne', one_mul]

theorem minorant (hR : 0 < R) (p : E →L[ℝ] ℝ)
    (hs : ∀ w, ‖w‖ ≤ R → g z + p (w - z) ≤ g w) (y : E) :
    p y + intercept R g z p * scale R y ≤ extend R g y := by
  have h := hs (project R y) (project_mem hR y)
  rw [map_sub] at h
  unfold extend intercept
  linarith [mul_le_mul_of_nonneg_left h (scale_pos R y).le,
    scale_apply_project R p y]

theorem contact (R : ℝ) (g : E → ℝ) (p : E →L[ℝ] ℝ) (x : E) :
    p x + intercept R g (project R x) p * scale R x = extend R g x := by
  unfold extend intercept
  linarith [scale_apply_project R p x]

/-- The extra slope depends on the norm, the radius and the query alone. -/
theorem scale_support (hR : 0 < R) (x : E) :
    ∃ d : E →L[ℝ] ℝ, ‖d‖ ≤ 1 / R ∧
      ∀ y, scale R x + d (y - x) ≤ scale R y := by
  by_cases hx : ‖x‖ ≤ R
  · have ht : scale R x = 1 := max_eq_left ((div_le_iff₀ hR).mpr (by simpa using hx))
    refine ⟨0, by simpa using (div_nonneg zero_le_one hR.le), ?_⟩
    intro y
    simpa [ht] using one_le_scale R y
  · obtain ⟨q, hq, heq⟩ := exists_dual_vector'' ℝ x
    have hex : q x = ‖x‖ := by simpa using heq
    have ht : scale R x = ‖x‖ / R :=
      max_eq_right ((le_div_iff₀ hR).mpr (by simpa using (le_of_not_ge hx)))
    refine ⟨R⁻¹ • q, ?_, ?_⟩
    · rw [norm_smul R⁻¹ q, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), one_div]
      simpa using mul_le_mul_of_nonneg_left hq (inv_pos.mpr hR).le
    · intro y
      rw [ht, ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub, hex]
      have h : q y / R ≤ scale R y :=
        (div_le_div_of_nonneg_right (apply_le q hq y) hR.le).trans (le_max_right _ _)
      rw [div_eq_mul_inv] at h ⊢
      linarith

/-- Conversion of a single oracle response, given a supporting slope of the scale. -/
theorem transfer_response (hg : Supported R g) (hR : 0 < R)
    (p d : E →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1)
    (hs : ∀ w, ‖w‖ ≤ R → g (project R x) + p (w - project R x) ≤ g w)
    (hd : ‖d‖ ≤ 1 / R) (hd' : ∀ y, scale R x + d (y - x) ≤ scale R y) :
    let q := p + intercept R g (project R x) p • d
    ‖q‖ ≤ 3 ∧ ∀ y, extend R g x + q (y - x) ≤ extend R g y := by
  obtain ⟨ha, ha'⟩ := intercept_bounds hg hR (project_mem hR x) p hp hs
  let a := intercept R g (project R x) p
  have ha0 : 0 ≤ a := ha
  change ‖p + a • d‖ ≤ 3 ∧ _
  constructor
  · calc
      ‖p + a • d‖ ≤ ‖p‖ + ‖a • d‖ := norm_add_le _ _
      _ = ‖p‖ + a * ‖d‖ := by rw [norm_smul a d, Real.norm_eq_abs, abs_of_nonneg ha0]
      _ ≤ 1 + (2 * R) * (1 / R) :=
        add_le_add hp (mul_le_mul ha' hd (norm_nonneg d) (by linarith))
      _ = 3 := by rw [mul_assoc (2 : ℝ), one_div, mul_inv_cancel₀ hR.ne']; norm_num
  · intro y
    change extend R g x + (p + a • d) (y - x) ≤ _
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      map_sub p, ← contact R g p x]
    have h := minorant hR p hs y
    change p y + a * scale R y ≤ _ at h
    change p x + a * scale R x + (p y - p x + a * d (y - x)) ≤ _
    linarith [mul_le_mul_of_nonneg_left (hd' y) ha0]

theorem extend_support (hg : Supported R g) (hR : 0 < R) (x : E) :
    ∃ q : E →L[ℝ] ℝ, ‖q‖ ≤ 3 ∧
      ∀ y, extend R g x + q (y - x) ≤ extend R g y := by
  obtain ⟨p, hp, hs⟩ := hg _ (project_mem hR x)
  obtain ⟨d, hd, hd'⟩ := scale_support hR x
  exact ⟨_, transfer_response hg hR p d hp hs hd hd'⟩

theorem convex_extend (hg : Supported R g) (hR : 0 < R) :
    ConvexOn ℝ Set.univ (extend R g) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨q, _, hs⟩ := extend_support hg hR (a • x + b • y)
  have h : ∀ w, extend R g (a • x + b • y) - q (a • x + b • y) + q w ≤ extend R g w := by
    intro w
    have h := hs w
    rw [map_sub] at h
    linarith
  let c := extend R g (a • x + b • y) - q (a • x + b • y)
  calc
    extend R g (a • x + b • y) = (a + b) * c + q (a • x + b • y) := by
      rw [hab, one_mul]; unfold c; ring
    _ = a * (c + q x) + b * (c + q y) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h x) ha)
      (mul_le_mul_of_nonneg_left (h y) hb)

theorem lipschitz_extend (hg : Supported R g) (hR : 0 < R) :
    LipschitzWith 3 (extend R g) := by
  have hl : ∀ x y, extend R g x - extend R g y ≤ 3 * ‖x - y‖ := by
    intro x y
    obtain ⟨q, hq, hs⟩ := extend_support hg hR x
    have h := hs y
    rw [← neg_sub x y, map_neg] at h
    have h' := (q.le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    rw [Real.norm_eq_abs] at h'
    linarith [le_abs_self (q (x - y))]
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have h := hl y x
  rw [norm_sub_rev] at h
  norm_num
  constructor <;> linarith [hl x y]

end Feasibility.Perspective
