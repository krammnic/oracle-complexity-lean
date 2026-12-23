import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Dimension-uniform interpolation and the number of hidden scales

Real positive b denotes the effective dimension. In the smooth problem
v=K, b=min(n,q), q=√(L/μ), and A=2048. In the nonsmooth problem take
v=V, q=max(n,V), A=65536. The proof carries explicit universal constants.
-/
noncomputable section
namespace Feasibility.Profile
open Real

def cost (b v : ℝ) : ℝ := b * log (1 + v/b)

theorem sandwich {b v : ℝ} (hb : 0 < b) (hv : 0 ≤ v) :
    b*v/(b+v) ≤ cost b v ∧ cost b v ≤ v := by
  have hp : 0 < 1 + v/b := by positivity
  unfold cost
  constructor
  · have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hb.le
    apply le_trans _ hh
    have he : b*v/(b+v) = b * (1-(1+v/b)⁻¹) := by
      field_simp
    exact he.le
  · have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hb.le
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hb.ne'] at hh
    exact hh

theorem small {b v : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hle : v ≤ b) :
    v/2 ≤ cost b v ∧ cost b v ≤ v := by
  refine ⟨le_trans ?_ (sandwich hb hv).1, (sandwich hb hv).2⟩
  apply (le_div_iff₀ (by positivity : 0 < b+v)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hle hv]

theorem large {b v : ℝ} (hb : 0 < b) (h : b ≤ v) :
    b * log (v/b) ≤ cost b v ∧ cost b v ≤ b * (1 + log (v/b)) := by
  have hv := hb.trans_le h
  have ht : 1 ≤ v/b := (le_div_iff₀ hb).mpr (by simpa)
  unfold cost
  constructor
  · exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) hb.le
  · have hh := log_le_log (by positivity : 0 < 1 + v/b)
      (show 1 + v/b ≤ 2 * (v/b) by linarith)
    rw [log_mul (by norm_num) (by positivity)] at hh
    exact mul_le_mul_of_nonneg_left
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) hb.le

def dimension (n : ℕ) (v q A : ℝ) := min n ⌊min v q / A⌋₊

theorem dimension_spec {n : ℕ} {v q A : ℝ} (hn : 0 < n) (ha : 1 ≤ A)
    (hv : A ≤ v) (hq : A ≤ q) :
    let m := dimension n v q A
    0 < m ∧ m ≤ n ∧ A*m ≤ v ∧ A*m ≤ q ∧ min (min (n:ℝ) q) v ≤ 2*A*m := by
  let k := ⌊min v q / A⌋₊
  have ha' : 0 < A := by linarith
  have h1 : 1 ≤ min v q / A := (le_div_iff₀ ha').mpr (by simpa using le_min hv hq)
  have hk : 1 ≤ k := Nat.le_floor (by simpa using h1)
  have hlow : A*k ≤ min v q := by
    rw [mul_comm]
    exact (le_div_iff₀ ha').mp (Nat.floor_le (by linarith))
  have hhi : min v q < ((k:ℝ)+1)*A :=
    (div_lt_iff₀ ha').mp (Nat.lt_floor_add_one _)
  have hm : A * (min n k:ℕ) ≤ min v q :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right n k)) ha'.le) hlow
  refine ⟨lt_min hn hk, min_le_left _ _, hm.trans (min_le_left _ _),
    hm.trans (min_le_right _ _), ?_⟩
  change min (min (n:ℝ) q) v ≤ 2*A*(min n k:ℕ)
  rcases le_total n k with h | h
  · rw [min_eq_left h]
    exact le_trans ((min_le_left _ _).trans (min_le_left _ _))
      (by nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) n)])
  · rw [min_eq_right h]
    have h1k : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hu : min (min (n:ℝ) q) v ≤ min v q :=
      le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_left h1k ha'.le]

/-- Number of scales ending at the first ratio at most one. -/
theorem first_failure {R : ℝ} (hR : 1 < R) :
    ∃ S : ℕ, 1 ≤ S ∧ R ≤ (4096:ℝ)^S ∧ ∀ s < S, (4096:ℝ)^s < R := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 4096)
  have he : ∃ k : ℕ, R ≤ (4096:ℝ)^k := ⟨k,hk.le⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he, fun s hs => lt_of_not_ge (Nat.find_min he hs)⟩
  have hh := Nat.find_spec he
  by_contra! h
  rw [show Nat.find he = 0 by omega, pow_zero] at hh
  exact (not_le_of_gt hR) hh

/-- R is the ratio of the first scale's guaranteed gap to the target.
Both families admit the same eighth-power bound on the aspect ratio. -/
theorem ratio_eighth {t R : ℝ} (h : 5 ≤ R)
    (hu : t ≤ 12800*R ∨ t ≤ 1024*R^2) : 1 + t ≤ R^8 := by
  have h2 : 25 ≤ R^2 := by nlinarith
  have h6 : 15625 ≤ R^6 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) h 6
    norm_num at hh
    exact hh
  have h8 : 15625*R^2 ≤ R^8 := by
    rw [show R^8 = R^6 * R^2 by ring]
    exact mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
  rcases hu with hu|hu <;> nlinarith

theorem smooth_ratio {t R : ℝ} (ht : 2048 ≤ t) (hR : t^2/65536 ≤ R) :
    5 ≤ R ∧ 1 + t ≤ R^8 := by
  have h : 5 ≤ R := by nlinarith
  exact ⟨h, ratio_eighth h (Or.inl (by nlinarith))⟩

theorem nonsmooth_ratio {t R : ℝ} (ht : 65536 ≤ t)
    (hR : min (√t / 32) (t / 12800) ≤ R) :
    5 ≤ R ∧ 1 + t ≤ R^8 := by
  have hs := Real.sq_sqrt (show 0 ≤ t by linarith)
  have hn := Real.sqrt_nonneg t
  rcases min_le_iff.mp hR with h|h
  · have h5 : 5 ≤ R := by nlinarith
    exact ⟨h5,ratio_eighth h5 (Or.inr (by nlinarith [sq_nonneg (√t-32*R)]))⟩
  · have h5 : 5 ≤ R := by linarith
    exact ⟨h5,ratio_eighth h5 (Or.inl (by linarith))⟩

theorem scales {b v m A R : ℝ} {S : ℕ} (hm : 0 < m) (hb : m ≤ b) (hv : 0 < v)
    (hsize : min b v ≤ 2*A*m) (ha : 1 ≤ A)
    (hR : 5 ≤ R) (hu : 1 + v/m ≤ R^8) (hs : 1 ≤ S) (hS : R ≤ (4096:ℝ)^S) :
    cost b v ≤ 65520 * A * (m * S) := by
  have hb' := hm.trans_le hb
  have ha' : 0 < A := by linarith
  have hs' : (1:ℝ) ≤ S := by exact_mod_cast hs
  have hr : 0 < R := by linarith
  have hlog := Real.log_le_log hr hS
  rw [Real.log_pow] at hlog
  have h4096 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4096)
  have hl : log (1+v/b) ≤ 32760 * S := by
    have hh := Real.log_le_log (by positivity : 0 < 1+v/b)
      ((add_le_add_left (div_le_div_of_nonneg_left hv.le hm hb) 1).trans hu)
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith [mul_le_mul_of_nonneg_left h4096 (Nat.cast_nonneg (α := ℝ) S)]
  rcases le_total b v with h | h
  · rw [min_eq_left h] at hsize
    unfold cost
    have h1 := mul_le_mul_of_nonneg_left hl hb'.le
    have h2 := mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ 32760*(S:ℝ))
    linarith only [h1,h2]
  · rw [min_eq_right h] at hsize
    have h1 := (sandwich hb' hv.le).2
    have ht := mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ A*m)
    linarith [mul_pos ha' hm]

/-- If the finite hard family at the selected dimension and number of
scales costs m*S/45 minus one, the full profile follows uniformly.
The two auxiliary ratio lemmas establish the last geometric premise. -/
theorem from_disclosures {n : ℕ} {v q A R Q : ℝ} {S : ℕ}
    (hn : 0 < n) (ha : 1 ≤ A) (hv : A ≤ v) (hq : A ≤ q) (hQ : 0 ≤ Q)
    (hR : 5 ≤ R) (hu : 1 + v/(dimension n v q A:ℝ) ≤ R^8)
    (hs : 1 ≤ S) (hS : R ≤ (4096:ℝ)^S)
    (hdisc : (dimension n v q A:ℝ)*S ≤ 45*(1+Q)) :
    1 + cost (min (n:ℝ) q) v ≤ (1 + 2948400*A)*(1+Q) := by
  obtain ⟨hm,hmn,_,hmq,hsize⟩ := dimension_spec hn ha hv hq
  have hm' : (0:ℝ) < dimension n v q A := by exact_mod_cast hm
  have hb : (dimension n v q A:ℝ) ≤ min (n:ℝ) q :=
    le_min (Nat.cast_le.mpr hmn) (le_trans (by simpa using mul_le_mul_of_nonneg_right ha hm'.le) hmq)
  have bound := scales hm' hb (by linarith : 0 < v) hsize ha hR hu hs hS
  have hA : 0 ≤ A := by linarith
  linarith only [bound, mul_le_mul_of_nonneg_left hdisc hA, hQ]

/-- The additive constant treats coarse accuracies without any oracle hypothesis. -/
theorem coarse {v b A Q : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hlt : v ≤ A) (hQ : 0 ≤ Q) :
    1 + cost b v ≤ (1+A)*(1+Q) := by
  nlinarith [(sandwich hb hv).2]

end Feasibility.Profile
