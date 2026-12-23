import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scalar progress of a cutting-plane iteration

The scalar estimates use the constants of the manuscript. The matrix
comparisons, derivative bounds and local Hessian argument are inputs.
The inner trajectory is controlled by an inductive budget, so a step
only needs to contract after its endpoint has been shown to be local.
-/

noncomputable section
namespace Feasibility.Progress

def c : ℝ := 1/10000000000
def w : ℝ := c^3
def ξ : ℝ := c^4
def α : ℝ := c*w/100000
def β : ℝ := w/100
def ζ : ℝ := w/16
def h₀ : ℝ := Real.log (101/100)
def η : ℝ := Real.log (1+w)
def rate : ℝ := 1-c/64
def top : ℝ := 10*c*Real.sqrt w

theorem cpos : 0 < c := by norm_num [c]
theorem wpos : 0 < w := by norm_num [w,c]
theorem sqrtw : Real.sqrt w = 1/1000000000000000 := by
  rw [show w = (1/1000000000000000 : ℝ)^2 by norm_num [w,c],
    Real.sqrt_sq (by norm_num)]

theorem rate_pos : 0 < rate := by norm_num [rate,c]
theorem top_pos : 0 < top := by norm_num [top,sqrtw,c]

/-- At tied maximum errors the signed off-diagonal terms can all be
charged to one row of squared projection entries. -/
theorem reference_derivative {ι : Type*} [Fintype ι] (p e : ι → ℝ)
    {σ E v : ℝ} (hE : 0 ≤ E) (hv : 0 ≤ v) (hs : σ ≤ 1)
    (hp : ∑ i, p i ^ 2 ≤ σ) (he : ∀ i, e i ≤ E) :
    -2*v ≤ 2*(σ*(E-v) - ∑ i, p i ^ 2 * e i) := by
  have H : ∑ i, p i ^ 2 * e i ≤ σ*E := by
    calc
      _ ≤ ∑ i, p i ^ 2 * E :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i) (sq_nonneg _))
      _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hp hE
  linarith only [H, mul_le_mul_of_nonneg_right hs hv]

theorem eta_bound : 9*w/10 ≤ η ∧ η ≤ w := by
  have h : 0 < 1+w := by norm_num [w,c]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hl
  unfold η
  constructor
  · have H : (1+w)⁻¹ ≤ 1 - 9*w/10 := by norm_num [w,c]
    linarith only [hl,H]
  · linarith only [Real.log_le_sub_one_of_pos h]

theorem h0_bound : h₀ ≤ 1/100 := by
  unfold h₀
  linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 101/100 by norm_num)]

theorem tanh_bound : 1/250 ≤ Real.tanh ((h₀-η)/2) := by
  let t := (h₀-η)/2
  have hp := Real.exp_pos (-t)
  have he : 251/249 ≤ Real.exp t / Real.exp (-t) := by
    rw [←Real.exp_sub, show t - -t = h₀ - η by unfold t; ring, Real.exp_sub]
    unfold h₀ η
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num [w,c])]
    norm_num [w,c]
  have hg := (le_div_iff₀ hp).mp he
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (le_div_iff₀ (Real.cosh_pos _)).mpr
  change 1/250 * Real.cosh t ≤ Real.sinh t
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith only [hg]

/-- Reference path after integrating the supporting-plane derivative
and applying the discrepancy derivative lower bound. -/
theorem correction_gain :
    c*w/10000 ≤ c/4 * η * Real.tanh ((h₀-η)/2) - η^2 := by
  have hη : 0 ≤ η := le_trans (by norm_num [w,c]) eta_bound.1
  have hl := mul_le_mul_of_nonneg_left tanh_bound (mul_nonneg (by norm_num [c] : 0 ≤ c/4) hη)
  have hu := pow_le_pow_left₀ hη eta_bound.2 2
  have hb : c*w/10000 ≤ c/4 * (9*w/10) * (1/250) - w^2 := by norm_num [c,w]
  linarith only [hb,hl,hu,mul_le_mul_of_nonneg_left eta_bound.1 cpos.le]

theorem insertion_gain : w/3 ≤ η/2 - h₀*w - ζ := by
  have h : w/3 ≤ 9*w/10/2 - (1/100)*w - ζ := by norm_num [ζ,w,c]
  linarith only [h,eta_bound.1,mul_le_mul_of_nonneg_right h0_bound wpos.le]

theorem deletion_gain {s : ℝ} (hs : 0 ≤ s) (hb : s ≤ β) :
    w/25 ≤ ζ + Real.log (1-s)/2 - 2*h₀*s := by
  have hsmall : s ≤ 1/2 := hb.trans (by norm_num [β,w,c])
  have hp : 0 < 1-s := by linarith
  have hinv : (1-s)⁻¹ ≤ 1 + 2*s := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hh : w/25 ≤ ζ - β - 2*(1/100)*β := by norm_num [ζ,β,w,c]
  linarith only [hh,hl,hb,hinv,mul_le_mul_of_nonneg_right h0_bound hs]

/-- The extra scalar curvature stays positive, even without the score. -/
theorem row_curvature {s z y : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : -1 ≤ z) (hz' : z ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    c/2 ≤ s+c-c/4*(z+y) ∧ s+c-c/4*(z+y) ≤ 2 := by
  unfold c
  constructor <;> linarith

/-- In a decrease of the scalar cap put u = Δ/h and r = A/h. Then
b = h/(h-Δ), and k is the new curvature multiplied by h². -/
theorem cap_edit {u r : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hw : u*(1+r) = w) :
    let b := (1-u)⁻¹
    let k := b^2 + 2*r*b^3
    w ≤ -Real.log (1-u) + r*b - r ∧
    b + r*b^2 - (1+r) ≤ u*k ∧ u * Real.sqrt k ≤ 2*w := by
  let b := (1-u)⁻¹
  let k := b^2 + 2*r*b^3
  have hw' : u ≤ w := by linarith only [hw, mul_nonneg hu hr]
  have hsmall : u ≤ 1/100 := hw'.trans (by norm_num [w,c])
  have hp : 0 < 1-u := by linarith
  have hb : 1 ≤ b := by
    unfold b
    rw [inv_eq_one_div, le_div_iff₀ hp]
    linarith
  have hb' : b ≤ 11/10 := by
    unfold b
    rw [inv_eq_one_div, div_le_iff₀ hp]
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hid : b - 1 = u*b := by
    have H : (1-u)*b = 1 := mul_inv_cancel₀ hp.ne'
    linarith only [H]
  refine ⟨?_, ?_, ?_⟩
  · have hl := Real.log_le_sub_one_of_pos hp
    have hbu : u ≤ b-1 := by linarith only [hid,mul_le_mul_of_nonneg_left hb hu]
    change w ≤ -Real.log (1-u) + r*b - r
    linarith only [hl, hw, mul_le_mul_of_nonneg_left hbu hr]
  · have h1 : b ≤ b^2 := by nlinarith
    have h2 : b*(b+1) ≤ 2*b^3 := by
      linarith only [h1, mul_le_mul_of_nonneg_left h1 hb0]
    change b + r*b^2 - (1+r) ≤ u*k
    calc
      _ = (b-1)*(1+r*(b+1)) := by ring
      _ = u*(b+r*(b*(b+1))) := by rw [hid]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hu
        unfold k
        linarith only [h1, mul_le_mul_of_nonneg_left h2 hr]
  · have h2 : b^2 ≤ 2 := (pow_le_pow_left₀ hb0 hb' 2).trans (by norm_num)
    have h3 : b^3 ≤ 2 := (pow_le_pow_left₀ hb0 hb' 3).trans (by norm_num)
    have hs : Real.sqrt k ≤ 2*(1+r) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by linarith, ?_⟩
      unfold k
      linarith only [h2, mul_le_mul_of_nonneg_left h3 hr, hr, sq_nonneg r]
    change u * Real.sqrt k ≤ 2*w
    linarith only [hw,mul_le_mul_of_nonneg_left hs hu]

inductive Edit
  | correction
  | insertion
  | deletion
  | cap

def gain : Edit → ℝ
  | .correction => c*w/10000
  | .insertion => w/3
  | .deletion => w/25
  | .cap => w

def perturbation : Edit → ℝ
  | .correction => 3*w
  | .insertion => 3*c*Real.sqrt w
  | .deletion => 2*β
  | .cap => 2*w

def limit : Edit → ℝ
  | .insertion => top
  | _ => 10*w

theorem limit_top (e : Edit) : limit e ≤ top := by
  cases e <;> simp only [limit, top, sqrtw] <;> norm_num [w,c]

/-- At a correction the score perturbation costs 2η and the discrepancy
derivative contributes at most νη/2. -/
theorem correction_perturbation : 2*η + c/4 * η/2 ≤ perturbation .correction := by
  have hb : 2*w + c/4*w/2 ≤ perturbation .correction := by
    norm_num [perturbation,w,c]
  linarith only [hb, eta_bound.2, mul_le_mul_of_nonneg_left eta_bound.2 cpos.le]

theorem insertion_perturbation :
    w + (c + w/(1+w))*(101/100)*Real.sqrt w ≤ perturbation .insertion := by
  simp only [perturbation, sqrtw]; norm_num [w,c]

theorem deletion_perturbation {s b : ℝ} (hs : 0 ≤ s) (hb : s ≤ β) (hb' : b ≤ 1) :
    s + s*b ≤ perturbation .deletion := by
  rw [perturbation]
  linarith only [hb,mul_le_mul_of_nonneg_left hb' hs]

/-- The factor 3/2 is a convenient upper bound for sqrt(2). The old
gradient may increase by a factor at most 2 upon deletion. -/
theorem initial_norm (e : Edit) {g : ℝ}
    (hg : g ≤ 3/2 * (2*ξ + perturbation e)) : g ≤ limit e := by
  refine hg.trans ?_
  cases e <;> simp only [perturbation, limit, top, sqrtw] <;> norm_num [β,ξ,w,c]

/-- Loss caused by all recentering steps fits into each gain with a
uniform positive remainder. -/
theorem net_gain (e : Edit) : α + 8*(limit e)^2/c ≤ gain e := by
  cases e <;> simp only [limit, top, sqrtw] <;> norm_num [gain,α,w,c]

theorem short_path : 2*(8*top/c) < 1/1000 := by
  norm_num [top,sqrtw,c]

/-- There is a common inner iteration count, independent of all data. -/
theorem fixed_steps : ∃ N : ℕ, 2 * top * rate ^ N ≤ ξ := by
  have h : 0 < 2*top := mul_pos (by norm_num) top_pos
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (by norm_num [ξ,c] : 0 < ξ) h) (by norm_num [rate,c] : rate < 1)
  exact ⟨N, by linarith only [(lt_div_iff₀ h).mp hN]⟩

/-- The budget L + 8g/c pays for the next step before the contraction
estimate can be used. The contraction is required only inside the local
ball. L is path length in the fixed inner metric. -/
theorem path {N : ℕ} (g L : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hstart : L 0 = 0) (h0 : g 0 ≤ top)
    (hstep : ∀ i < N, L (i+1) ≤ L i + g i/8)
    (hloc : ∀ i < N, 2 * L (i+1) ≤ 1/100 → g (i+1) ≤ rate * g i) :
    L N + 8*g N/c ≤ 8*g 0/c ∧ g N ≤ g 0 * rate ^ N := by
  induction N with
  | zero => simp [hstart]
  | succ j ih =>
    obtain ⟨hl,hr⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi => hloc i (Nat.lt_succ_of_lt hi))
    have hj := hstep j (Nat.lt_succ_self j)
    have hlen : 2*L (j+1) ≤ 1/100 := by
      have hh := short_path
      unfold c at hl hh
      linarith only [hj,hl,h0,hh,hg j]
    have hcont := hloc j (Nat.lt_succ_self j) hlen
    constructor
    · unfold rate c at hcont
      unfold c at hl ⊢
      linarith only [hl,hj,hcont]
    · rw [pow_succ]
      linarith only [hcont,mul_le_mul_of_nonneg_left hr rate_pos.le]

/-- At the shared fixed number of steps, the new point remains local,
the dual centering invariant is restored, and the total gain exceeds α.
The last assumption is the convex tangent estimate at the old center. -/
theorem recenter {N : ℕ} (e : Edit) (g L : ℕ → ℝ)
    {distance finalGrad before edited after : ℝ}
    (hN : 2 * top * rate ^ N ≤ ξ)
    (hg : ∀ i, 0 ≤ g i) (hstart : L 0 = 0)
    (hg0 : g 0 ≤ 3/2 * (2*ξ + perturbation e))
    (hstep : ∀ i < N, L (i+1) ≤ L i + g i/8)
    (hloc : ∀ i < N, 2 * L (i+1) ≤ 1/100 → g (i+1) ≤ rate * g i)
    (hd : distance ≤ 2*L N) (hfinal : finalGrad ≤ 2*g N)
    (hedit : before + gain e ≤ edited) (htan : edited - g 0 * L N ≤ after) :
    distance < 1/1000 ∧ finalGrad ≤ ξ ∧ before + α ≤ after := by
  have he := initial_norm e hg0
  have h0 := he.trans (limit_top e)
  obtain ⟨hl,hr⟩ := path g L hg hstart h0 hstep hloc
  have hlen : L N ≤ 8*g 0/c := by linarith only [hl, div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (hg N)) cpos.le]
  refine ⟨?_,?_,?_⟩
  · have hh := short_path
    unfold c at hlen hh
    linarith only [hd,hlen,h0,hh]
  · linarith only [hN,hfinal,hr,mul_le_mul_of_nonneg_right h0 (pow_nonneg rate_pos.le N)]
  · have hnet := net_gain e
    have hloss := mul_le_mul_of_nonneg_left hlen (hg 0)
    have hsq := pow_le_pow_left₀ (hg 0) he 2
    unfold c at hloss hnet
    linarith only [hloss,hnet,hsq,htan,hedit]

/-- The local lower quadratic has an occurrence-independent lower bound. -/
theorem lower_quadratic (d : ℝ) :
    -(4*ξ^2/c) ≤ -ξ*d + c/16 * d^2 := by
  have hh := sq_nonneg (c*d - 8*ξ)
  unfold c at hh ⊢
  linarith only [hh]

/-- Restrict the potential to the unit-parameter segment from the center
to a comparison point, with d the total length in the current metric.
Only the chord inequality and a local quadratic lower estimate are used. -/
theorem endpoint (p : ℝ → ℝ) {d : ℝ}
    (hchord : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p t ≤ (1-t)*p 0 + t*p 1)
    (hloc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t*d ≤ 1/100 →
      p 0 + (-ξ*(t*d) + c/16*(t*d)^2) ≤ p t) :
    p 0 ≤ p 1 + 4*ξ^2/c := by
  by_cases hd : d ≤ 1/100
  · have hh := hloc 1 (by norm_num) le_rfl (by simpa using hd)
    rw [one_mul] at hh
    linarith only [hh,lower_quadratic d]
  · have hd' : 0 < d := by linarith
    let t := (1/100)/d
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ 1 := (div_le_one hd').mpr (le_of_not_ge hd)
    have he : t*d = 1/100 := div_mul_cancel₀ _ hd'.ne'
    have hh := hloc t ht.le ht' he.le
    rw [he] at hh
    have hpos : 0 ≤ -ξ*(1/100) + c/16*(1/100)^2 := by norm_num [ξ,c]
    have hh' : p 0 ≤ p 1 := by
      refine le_of_mul_le_mul_left ?_ ht
      linarith only [hh,hpos,hchord t ht.le ht']
    linarith only [hh',show 0 ≤ 4*ξ^2/c by norm_num [ξ,c]]

/-- The discrepancy penalty has the closed formula
2 log(exp x + 1) - x - 2 log 2. -/
def psi (x : ℝ) : ℝ := 2*Real.log (Real.cosh (x/2))

theorem psi_formula (x : ℝ) :
    psi x = 2*Real.log (Real.exp x + 1) - x - 2*Real.log 2 := by
  have he : Real.cosh (x/2) = (Real.exp x + 1)/(2 * Real.exp (x/2)) := by
    rw [Real.cosh_eq, Real.exp_neg, show Real.exp x =
      Real.exp (x/2) * Real.exp (x/2) by rw [←Real.exp_add]; congr 1; ring]
    field_simp
    left; ring
  unfold psi
  rw [he, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  ring

def slope (x : ℝ) := (Real.exp x - 1)/(Real.exp x + 1)

theorem psi_deriv (x : ℝ) : HasDerivAt psi (slope x) x := by
  have he := ((Real.hasDerivAt_exp x).add_const 1).log
    (by change Real.exp x + 1 ≠ 0; positivity)
  have hh := (((he.const_mul 2).sub (hasDerivAt_id' x)).sub_const (2*Real.log 2))
  rw [show psi = (fun z => 2*Real.log (Real.exp z + 1) - z - 2*Real.log 2)
    from funext psi_formula]
  convert hh using 1
  unfold slope
  field_simp
  ring

theorem slope_bound {x : ℝ} (hx : h₀-η ≤ x) : 1/250 ≤ slope x := by
  have he := Real.exp_le_exp.mpr hx
  rw [Real.exp_sub] at he
  unfold h₀ η at he
  rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num [w,c])] at he
  have hl : 251/249 ≤ Real.exp x := le_trans (by norm_num [w,c]) he
  unfold slope
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hl]

/-- Integrate a one-sided derivative bound on a segment. -/
theorem increase {r : ℝ} (he : 0 ≤ r) {f f' b b' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc 0 r, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Set.Icc 0 r, HasDerivAt b (b' t) t)
    (h0 : b 0 ≤ f 0) (hder : ∀ t ∈ Set.Icc 0 r, b' t ≤ f' t) :
    b r ≤ f r := by
  have hsub : Set.Ico (0:ℝ) r ⊆ Set.Icc 0 r := Set.Ico_subset_Icc_self
  exact image_le_of_deriv_right_le_deriv_boundary
    (f := b) (f' := b') (B := f) (B' := f') (a := 0) (b := r)
    (fun t ht => (hb t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hb t (hsub ht)).hasDerivWithinAt) h0
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (hsub ht)).hasDerivWithinAt)
    (fun t ht => hder t (hsub ht)) ⟨he,le_rfl⟩

/-- A reference update with arbitrary ties. V is the varying affine
support value. Its derivative is supplied by the score formula. The
discrepancy derivative and the integration are proved here. -/
theorem reference_edit {ι : Type*} [Fintype ι] (V σ : ℝ → ℝ)
    (p e : ℝ → ι → ℝ) {E : ℝ} (hE : h₀ ≤ E)
    (hs : ∀ t ∈ Set.Icc 0 η, σ t ≤ 1)
    (hp : ∀ t ∈ Set.Icc 0 η, ∑ i, p t i ^ 2 ≤ σ t)
    (he : ∀ t ∈ Set.Icc 0 η, ∀ i, e t i ≤ E)
    (hV : ∀ t ∈ Set.Icc 0 η, HasDerivAt V
      (2*(σ t*(E-t) - ∑ i, p t i ^ 2 * e t i)) t) :
    V 0 - c/4 * psi E + gain .correction ≤ V η - c/4 * psi (E-η) := by
  let D := fun t => 2*(σ t*(E-t) - ∑ i, p t i ^ 2 * e t i)
  let a := c/4 * (1/250)
  have hE0 : 0 ≤ E := le_trans (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 101/100)) hE
  have H := increase (r := η) (le_trans (by norm_num [w,c]) eta_bound.1)
    (f := fun t => V t - c/4 * psi (E-t)) (f' := fun t => D t - c/4*(slope (E-t)*(-1)))
    (b := fun t => V 0 - c/4 * psi E + a*t - t^2) (b' := fun t => a-2*t)
    (by
      intro t ht
      exact (hV t ht).sub (((psi_deriv (E-t)).comp t
        ((hasDerivAt_id' t).const_sub E)).const_mul (c/4)))
    (by
      intro t _
      convert ((((hasDerivAt_id' t).const_mul a).const_add (V 0 - c/4 * psi E)).sub
        ((hasDerivAt_id' t).pow 2)) using 1
      norm_num)
    (by simp)
    (by
      intro t ht
      have hl := reference_derivative (p t) (e t) hE0 ht.1 (hs t ht) (hp t ht) (he t ht)
      have hh := slope_bound (x := E-t) (by linarith only [hE,ht.2])
      unfold a D
      linarith only [hl,mul_le_mul_of_nonneg_left hh cpos.le])
  have hη : 0 ≤ η := le_trans (by norm_num [w,c]) eta_bound.1
  have hh : gain .correction ≤ a*(9*w/10) - w^2 := by norm_num [gain,a,w,c]
  have ha : 0 ≤ a := by norm_num [a,c]
  linarith only [H,hh,pow_le_pow_left₀ hη eta_bound.2 2,mul_le_mul_of_nonneg_left eta_bound.1 ha]

def curvature (x : ℝ) : ℝ := 2*Real.exp x/(Real.exp x + 1)^2

theorem slope_deriv (x : ℝ) : HasDerivAt slope (curvature x) x := by
  have hp := Real.hasDerivAt_exp x
  have hd := (hp.sub_const 1).div (hp.add_const 1)
    (by change Real.exp x + 1 ≠ 0; positivity)
  convert hd using 1
  unfold curvature
  ring

theorem psi_second_bounds (x : ℝ) : -1 ≤ slope x ∧ slope x ≤ 1 ∧
    0 ≤ curvature x ∧ curvature x ≤ 1/2 := by
  unfold slope curvature
  have h := Real.exp_pos x
  refine ⟨?_,?_,by positivity,?_⟩
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [sq_nonneg (Real.exp x - 1)]

/-- Per-row coefficient of the spatial Hessian. The case σ = 0 also
bounds the curvature of the scalar term retained by the deletion rule. -/
theorem hessian_coefficient (x : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    c/2 ≤ σ+c-c/4*(slope x+curvature x) ∧ σ+c-c/4*(slope x+curvature x) ≤ 2 := by
  obtain ⟨ha,hb,hc,hd⟩ := psi_second_bounds x
  exact row_curvature hσ hσ' ha hb hc hd

/-- This is the one-step contraction in an orthonormal eigenbasis of the
averaged Hessian, in the coordinates of the fixed inner metric. -/
theorem spectral_contraction {ι : Type*} [Fintype ι] (g lam : ι → ℝ)
    {before after : ℝ} (hb : 0 ≤ before) (hb' : before^2 = ∑ i, g i ^ 2)
    (ha' : after^2 = ∑ i, ((1 - lam i / 8) * g i)^2)
    (hlo : ∀ i, c/8 ≤ lam i) (hhi : ∀ i, lam i ≤ 8) :
    after ≤ rate * before := by
  have H (i : ι) : ((1 - lam i / 8) * g i)^2 ≤ rate^2 * (g i)^2 := by
    have hl : 0 ≤ 1 - lam i / 8 := by linarith only [hhi i]
    have hu : 1 - lam i / 8 ≤ rate := by unfold rate; linarith only [hlo i]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2) (sq_nonneg _)
  have he : after^2 ≤ (rate*before)^2 := by
    rw [ha', mul_pow, hb', Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => H i)
  by_contra! h
  have hn := mul_nonneg rate_pos.le hb
  nlinarith only [he, h, hn]

/-- At insertion, changes in the old scores are downward. The error
caused by these changes is bounded with the l1 norm. -/
theorem insert_old_rows {ι : Type*} [Fintype ι] (d e : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i ≤ w/(1+w)) (he : ∀ i, e i ≤ h₀) :
    gain .insertion ≤ η/2 - (∑ i, d i * e i) - ζ := by
  have h0 : 0 ≤ h₀ := Real.log_nonneg (by norm_num)
  have hw : w/(1+w) ≤ w := by
    apply (div_le_iff₀ (by norm_num [w,c])).mpr
    linarith only [sq_nonneg w]
  have H : ∑ i, d i * e i ≤ w*h₀ := by
    calc
      _ ≤ ∑ i, d i * h₀ :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i) (hd i))
      _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hs.trans hw) h0
  rw [gain]
  linarith only [H,insertion_gain]

theorem delete_old_rows {ι : Type*} [Fintype ι] (d e : ι → ℝ)
    {s y : ℝ} (hs : 0 ≤ s) (hb : s ≤ β) (hy : y ≤ h₀)
    (hd : ∀ i, 0 ≤ d i) (hsum : ∑ i, d i ≤ s) (he : ∀ i, -h₀ ≤ e i) :
    gain .deletion ≤ ζ + Real.log (1-s)/2 - s*y + ∑ i, d i * e i := by
  have h0 : 0 ≤ h₀ := Real.log_nonneg (by norm_num)
  have H : -(s*h₀) ≤ ∑ i, d i * e i := by
    calc
      _ ≤ ∑ i, d i * (-h₀) := by
        rw [←Finset.sum_mul]
        linarith only [mul_le_mul_of_nonneg_right hsum h0]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i) (hd i))
  rw [gain]
  linarith only [H, deletion_gain hs hb, mul_le_mul_of_nonneg_left hy hs]

/-- Integrating the directional Hessian lower bound twice gives the
quadratic comparison on the initial part of a chord. -/
theorem endpoint_of_derivatives (p p' p'' : ℝ → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hchord : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p t ≤ (1-t)*p 0 + t*p 1)
    (hcenter : -ξ*d ≤ p' 0)
    (hloc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t*d ≤ 1/100 →
      HasDerivAt p (p' t) t ∧ HasDerivAt p' (p'' t) t ∧ c/8*d^2 ≤ p'' t) :
    p 0 ≤ p 1 + 4*ξ^2/c := by
  apply endpoint p (d := d) hchord
  intro t ht ht' htd
  have H (s : ℝ) (hs : s ∈ Set.Icc 0 t) :=
    hloc s hs.1 (hs.2.trans ht') ((mul_le_mul_of_nonneg_right hs.2 hd).trans htd)
  have h1 (s : ℝ) (hs : s ∈ Set.Icc 0 t) : -ξ*d + (c/8*d^2)*s ≤ p' s := by
    have Hs (u : ℝ) (hu : u ∈ Set.Icc 0 s) := H u ⟨hu.1,hu.2.trans hs.2⟩
    refine increase (r := s) hs.1 (f := p') (f' := p'')
      (b := fun u => -ξ*d + (c/8*d^2)*u) (b' := fun _ => c/8*d^2)
      (fun u hu => (Hs u hu).2.1) ?_ (by simpa using hcenter)
      (fun u hu => (Hs u hu).2.2)
    intro u _
    simpa using (((hasDerivAt_id' u).const_mul (c/8*d^2)).const_add (-ξ*d))
  refine increase ht (f := p) (f' := p')
    (b := fun s => p 0 + (-ξ*(s*d) + c/16*(s*d)^2))
    (b' := fun s => -ξ*d + (c/8*d^2)*s)
    (fun s hs => (H s hs).1) ?_ (by simp) h1
  intro s _
  have hsd := (hasDerivAt_id' s).mul_const d
  convert (((hsd.const_mul (-ξ)).add ((hsd.pow 2).const_mul (c/16))).const_add (p 0)) using 1
  norm_num
  ring

/-- An explicit scalar check of the local Hessian comparison. All
summands are nonnegative. For each row the current denominator divided by
the one at the previous point lies in [0.99,1.01]. -/
theorem nearby_row {z q : ℝ} (hz : 99/100 ≤ z) (hz' : z ≤ 101/100)
    (hq : c/2 ≤ q) (hq' : q ≤ 2) :
    c/4 ≤ q/z^2 ∧ q/z^2 ≤ 4 := by
  have hz0 : 0 < z := by linarith
  have hlo : 1/2 ≤ z^2 := le_trans (by norm_num : (1:ℝ)/2 ≤ (99/100)^2)
    (pow_le_pow_left₀ (by norm_num) hz _)
  have hhi : z^2 ≤ 2 := (pow_le_pow_left₀ hz0.le hz' 2).trans (by norm_num)
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · linarith only [hq,mul_le_mul_of_nonneg_left hhi cpos.le]
  · linarith only [hq',hlo]

theorem nearby_cap {z a b : ℝ} (hz : 99/100 ≤ z) (hz' : z ≤ 101/100)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)/2 ≤ a/z^2 + b/z^3 ∧ a/z^2 + b/z^3 ≤ 2*(a+b) := by
  have hz0 : 0 < z := by linarith
  have low {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (ht' : t ≤ 2) : x/2 ≤ x/t := by
    apply (le_div_iff₀ ht).mpr
    linarith only [mul_le_mul_of_nonneg_left ht' hx]
  have high {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (ht' : 1/2 ≤ t) : x/t ≤ 2*x := by
    apply (div_le_iff₀ ht).mpr
    linarith only [mul_le_mul_of_nonneg_left ht' hx]
  constructor
  · have h2 := low ha (pow_pos hz0 2) ((pow_le_pow_left₀ hz0.le hz' 2).trans (by norm_num))
    have h3 := low hb (pow_pos hz0 3) ((pow_le_pow_left₀ hz0.le hz' 3).trans (by norm_num))
    linarith only [h2,h3]
  · have h2 := high ha (pow_pos hz0 2) (le_trans (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hz 2))
    have h3 := high hb (pow_pos hz0 3) (le_trans (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hz 3))
    linarith only [h2,h3]

/-- For any test direction, combine its regularizer, cap and row quadratic
forms. The scalar metric bounds represent M between J/2 and 2J. -/
theorem hessian_comparison {ι : Type*} [Fintype ι] (u z q : ι → ℝ)
    {reg cap cap' M : ℝ} (hreg : 0 ≤ reg) (hcap : 0 ≤ cap)
    (hc : cap/2 ≤ cap') (hc' : cap' ≤ 2*cap)
    (hz : ∀ i, 99/100 ≤ z i) (hz' : ∀ i, z i ≤ 101/100)
    (hq : ∀ i, c/2 ≤ q i) (hq' : ∀ i, q i ≤ 2)
    (hm : (reg + cap + ∑ i, u i ^ 2)/2 ≤ M)
    (hm' : M ≤ 2*(reg + cap + ∑ i, u i ^ 2)) :
    c/8 * M ≤ reg + cap' + ∑ i, (q i/(z i)^2) * (u i)^2 ∧
    reg + cap' + ∑ i, (q i/(z i)^2) * (u i)^2 ≤ 8*M := by
  have H (i : ι) := nearby_row (hz i) (hz' i) (hq i) (hq' i)
  constructor
  · have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_right (H i).1 (sq_nonneg (u i)))
    rw [←Finset.mul_sum] at hh
    unfold c at hh ⊢
    linarith only [hreg,hcap,hc,hm',hh]
  · have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_right (H i).2 (sq_nonneg (u i)))
    rw [←Finset.mul_sum] at hh
    linarith only [hreg,hcap,hc',hm,hh]

/-- One complete scalar progress argument. The local spectral hypothesis
provides coordinates of the gradient in an eigenbasis of the averaged
Hessian. Only steps whose endpoints are already local need this witness.
The same N works for each edit and in every dimension. -/
theorem uniform_recenter :
    ∃ N : ℕ, ∀ (e : Edit) (g L : ℕ → ℝ)
      (distance finalGrad before edited after : ℝ),
      (∀ i, 0 ≤ g i) → L 0 = 0 →
      g 0 ≤ 3/2 * (2*ξ + perturbation e) →
      (∀ i < N, L (i+1) ≤ L i + g i/8) →
      (∀ i < N, 2 * L (i+1) ≤ 1/100 →
        ∃ (d : ℕ) (u l : Fin d → ℝ), (g i)^2 = ∑ j, (u j)^2 ∧
        (g (i+1))^2 = ∑ j, ((1 - l j / 8) * u j)^2 ∧
        (∀ j, c/8 ≤ l j) ∧ (∀ j, l j ≤ 8)) →
      distance ≤ 2*L N → finalGrad ≤ 2*g N →
      before + gain e ≤ edited → edited - g 0 * L N ≤ after →
      distance < 1/1000 ∧ finalGrad ≤ ξ ∧ before + α ≤ after := by
  obtain ⟨N,hN⟩ := fixed_steps
  refine ⟨N,?_⟩
  intro e g L distance finalGrad before edited after hg hstart hg0 hstep hspec hd hf he ht
  refine recenter e g L hN hg hstart hg0 hstep ?_ hd hf he ht
  intro i hi hlocal
  obtain ⟨d,u,l,hu,hv,hl,hr⟩ := hspec i hi hlocal
  exact spectral_contraction u l (hg i) hu hv hl hr

/-- Cap gradient change measured in the updated scalar curvature. -/
theorem cap_gradient {u r : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hw : u*(1+r) = w) :
    let b := (1-u)⁻¹
    let k := b^2 + 2*r*b^3
    (b + r*b^2 - (1+r)) / Real.sqrt k ≤ perturbation .cap := by
  let b := (1-u)⁻¹
  let k := b^2 + 2*r*b^3
  have huw : u ≤ w := by linarith only [hw, mul_nonneg hu hr]
  have hup : u < 1 := huw.trans_lt (by norm_num [w,c])
  have hb : 0 < b := inv_pos.mpr (sub_pos.mpr hup)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨_,hg,hs⟩ := cap_edit hr hu hw
  change b + r*b^2 - (1+r) ≤ u*k at hg
  change u * Real.sqrt k ≤ 2*w at hs
  change (b + r*b^2 - (1+r)) / Real.sqrt k ≤ 2*w
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hk)).mpr
  have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg k)
  rw [mul_assoc, ←sq, Real.sq_sqrt hk.le] at h
  exact hg.trans h

end Feasibility.Progress
