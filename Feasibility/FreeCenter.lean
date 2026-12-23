import Feasibility.FreeGap

/-! # The approximate minimizer and its global growth estimate -/
noncomputable section
namespace Feasibility.Free
open Determinant Endpoint Edits Matrix
open scoped Matrix

section Scalar
variable {U A s t z p D : ℝ}

theorem cap_gap (hU : 0 < U) (hA : 0 ≤ A) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hs : 0 < s) (ht : 0 < t) (hz : z = (1-p)*s+p*t) (hb : z ≤ 2*s) :
    cap U A z + penalty*p^2/64*(rel s t)^2 ≤ (1-p)*cap U A s + p*cap U A t := by
  have hz' : 0 < z := by nlinarith
  have hg := scalar_gap hp hp' hs ht hz hb
  have hi : A/z ≤ (1-p)*(A/s)+p*(A/t) := by
    have h : ((1-p)*(A/s)+p*(A/t)-A/z)*(s*t*z) = A*p*(1-p)*(s-t)^2 := by
      field_simp
      rw [hz]
      ring
    have h0 := show 0 ≤ 1-p by linarith
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (show 0 < s*t*z by positivity)
    rw [h]; positivity
  unfold cap penalty
  rw [Real.log_div hU.ne' hz'.ne',Real.log_div hU.ne' hs.ne',Real.log_div hU.ne' ht.ne']
  linarith only [hi,hg,show 0 ≤ p^2*(rel s t)^2 by positivity]

end Scalar
variable {ι d : Type*} [Fintype d] [DecidableEq d] [Fintype ι] {p : ℝ}

structure Data (d ι : Type*) where
  l : d → ℝ
  M : Matrix ι d ℝ
  b : ι → ℝ
  ρ : ι → ℝ
  H : ℝ
  v : d → ℝ
  U : ℝ
  A : ℝ
  hl : ∀ j, 0 < l j
  hρ : ∀ i, 0 < ρ i
  hU : 0 < U
  hA : 0 ≤ A

namespace Data
variable (P : Data d ι) (x y : d → ℝ)
def s (i : ι) := P.b i + (P.M *ᵥ x) i
def h := P.H + P.v ⬝ᵥ x
def ok := (∀ i, 0 < P.s x i) ∧ 0 < P.h x
def mat := gram P.l (slackRows P.M (P.s x))
def value := ridgeSq P.l x/2 + barrier P.l P.M P.ρ (P.s x) + cap P.U P.A (P.h x)
def good := P.ok x ∧ ∀ z, P.ok z → P.value x ≤ P.value z + tol
def dist := Real.sqrt ((y-x) ⬝ᵥ P.mat x *ᵥ (y-x) + (rel (P.h x) (P.h y))^2)

theorem posdef : (P.mat x).PosDef := gram_pos P.hl _

theorem exists_good {B : ℝ} (hB : ∀ y, P.ok y → B ≤ P.value y) (ho : ∃ x, P.ok x) :
    ∃ x, P.good x := by
  let V := P.value '' {y | P.ok y}
  have hav : V.Nonempty := Set.Nonempty.image _ ho
  have hb : BddBelow V := by
    refine ⟨B,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hB y hy
  obtain ⟨_,⟨x,hx,rfl⟩,ht⟩ := exists_lt_of_csInf_lt hav
    (lt_add_of_pos_right (sInf V) (by norm_num [tol] : 0 < tol))
  exact ⟨x,hx,fun z hz => ht.le.trans (add_le_add_right (csInf_le hb ⟨z,hz,rfl⟩) _)⟩

omit [DecidableEq d] [Fintype ι] in
theorem move (i : ι) : (P.M *ᵥ (y-x)) i = P.s y i - P.s x i := by
  simp [s,mulVec_sub]

theorem dist_sq (hx : P.ok x) :
    (P.dist x y)^2 = ridgeSq P.l (y-x) +
       (∑ i, (rel (P.s x i) (P.s y i))^2) + (rel (P.h x) (P.h y))^2 := by
  rw [dist,Real.sq_sqrt (add_nonneg (form_nonneg (P.posdef x) _) (sq_nonneg _)),mat,gram_form]
  simp_rw [slack_displacement P.M (y-x) _ _ hx.1 (P.move x y)]

theorem controls (hx : P.ok x) :
    (∀ i, |rel (P.s x i) (P.s y i)| ≤ P.dist x y) ∧
    |rel (P.h x) (P.h y)| ≤ P.dist x y := by
  have hd : 0 ≤ P.dist x y := Real.sqrt_nonneg _
  have hu : 0 ≤ ridgeSq P.l (y-x) := Finset.sum_nonneg fun j _ =>
    mul_nonneg (P.hl j).le (sq_nonneg _)
  have he := P.dist_sq x y hx
  constructor
  · intro i
    have h1 := Finset.single_le_sum (f := fun i => (rel (P.s x i) (P.s y i))^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    dsimp only at h1
    apply (sq_le_sq₀ (abs_nonneg _) hd).mp
    rw [sq_abs]
    linarith only [h1,hu,he,sq_nonneg (rel (P.h x) (P.h y))]
  · apply (sq_le_sq₀ (abs_nonneg _) hd).mp
    rw [sq_abs,he]
    exact le_add_of_nonneg_left (add_nonneg hu (Finset.sum_nonneg fun _ _ => sq_nonneg _))

omit [DecidableEq d] [Fintype ι] in
theorem ridge_gap (hp : 0 < p) (hp' : p ≤ 1/2) :
    ridgeSq P.l ((1-p) • x + p • y)/2 + penalty*p^2/64 * ridgeSq P.l (y-x) ≤
      (1-p) * (ridgeSq P.l x/2) + p * (ridgeSq P.l y/2) := by
  have hu : penalty*p^2/64 ≤ p*(1-p)/2 := by unfold penalty; nlinarith
  unfold ridgeSq
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg (P.hl i).le (sq_nonneg (y i-x i)))]

theorem growth (hx : P.good x) (hy : P.ok y) :
    P.value x + penalty/64*(P.dist x y)^2/(2+P.dist x y) ≤
      P.value y + tol*(2+P.dist x y) := by
  let D := P.dist x y
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  let p := 1/(2+D)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hp0 : 0 < 1-p := by linarith
  let z := (1-p) • x + p • y
  have hz (i) : P.s z i = (1-p)*P.s x i + p*P.s y i := by
    simp only [s,z,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hz' : P.h z = (1-p)*P.h x + p*P.h y := by
    simp only [h,z,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  have hnear (a b c : ℝ) (ha : 0 < a) (hc : c = (1-p)*a+p*b)
      (hh : |rel a b| ≤ D) : c ≤ 2*a := by
    have hh' := (abs_le.mp hh).2
    rw [rel,sub_le_iff_le_add,div_le_iff₀ ha] at hh'
    rw [hc]
    unfold p
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hs,hc⟩ := P.controls x y hx.1
  have hzok : P.ok z :=
    ⟨fun i => (hz i).symm ▸ add_pos (mul_pos hp0 (hx.1.1 i)) (mul_pos hp (hy.1 i)),
      hz'.symm ▸ add_pos (mul_pos hp0 hx.1.2) (mul_pos hp hy.2)⟩
  have ha := barrier_gap P.hl P.M P.ρ _ _ _ hp hp' hx.1.1 hy.1 hz
    (fun i => hnear _ _ _ (hx.1.1 i) (hz i) (hs i))
  have hb := cap_gap P.hU P.hA hp hp' hx.1.2 hy.2 hz' (hnear _ _ _ hx.1.2 hz' hc)
  have hr := P.ridge_gap x y hp hp'
  have hv : P.value z + penalty*p^2/64 * D^2 ≤ (1-p)*P.value x + p*P.value y := by
    unfold D
    rw [P.dist_sq x y hx.1]
    unfold value
    unfold z at *
    linarith only [ha,hb,hr]
  have he : p * (2+D) = 1 := by unfold p; field_simp
  have hu : p * (P.value x + penalty/64*D^2/(2+D)) = p*P.value x + penalty*p^2/64*D^2 := by
    rw [div_eq_mul_one_div (_ * D^2) (2+D)]
    change p * (P.value x + penalty/64*D^2*p) = _
    ring
  apply le_of_mul_le_mul_left _ hp
  change p * (P.value x + penalty/64*D^2/(2+D)) ≤ p*(P.value y + tol*(2+D))
  rw [hu,mul_add p (P.value y),mul_left_comm p tol,he]
  linarith only [hx.2 z hzok,hv]

end Data
end Feasibility.Free
