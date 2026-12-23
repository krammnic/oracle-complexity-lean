import Feasibility.FreeMetric

/-! # Progress under an arbitrary nonzero cut, with no supplied run -/
noncomputable section
namespace Feasibility.Free
open Determinant Endpoint Edits Matrix
open scoped Matrix

theorem far {x y D : ℝ} (hd : 1/2 ≤ D)
    (h : x + penalty/64*D^2/(2+D) ≤ y + tol*(2+D)) :
    x + gain + penalty*(D/1024) ≤ y := by
  have hh : gain + penalty*(D/1024) + tol*(2+D) ≤ penalty/64*D^2/(2+D) := by
    rw [le_div_iff₀ (by linarith : 0 < 2+D)]
    unfold gain tol penalty
    linarith only [hd,sq_nonneg (D-1/2)]
  linarith only [hh,h]

variable {ι d : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
namespace Data
variable (P : Data d ι) (x y a : d → ℝ)
def insert (ha : a ≠ 0) : Data d (ι ⊕ Unit) where
  l := P.l
  M := attach P.M a
  b := extend P.b (P.width x a - a ⬝ᵥ x)
  ρ := extend P.ρ (P.width x a)
  H := P.H
  v := P.v
  U := P.U
  A := P.A
  hl := P.hl
  hρ := by
    rintro (i|u)
    · exact P.hρ i
    · exact P.width_pos x a ha
  hU := P.hU
  hA := P.hA

theorem inserted_slack (ha : a ≠ 0) :
    (P.insert x a ha).s y = extend (P.s y) (P.width x a + a ⬝ᵥ (y-x)) := by
  funext i
  cases i with
  | inl i => rfl
  | inr u =>
    change P.width x a - a ⬝ᵥ x + a ⬝ᵥ y = P.width x a + a ⬝ᵥ (y-x)
    rw [dotProduct_sub]; ring

theorem inserted_ok (ha : a ≠ 0) (hx : P.ok x) : (P.insert x a ha).ok x := by
  refine ⟨?_,hx.2⟩
  rw [P.inserted_slack,sub_self,dotProduct_zero,add_zero]
  rintro (i|u)
  · exact hx.1 i
  · exact P.width_pos x a ha

theorem inserted_value (ha : a ≠ 0) :
    let t := P.width x a + a ⬝ᵥ (y-x)
    (P.insert x a ha).value y = P.value y + Real.log (1+quad (P.mat y) (scaled a t))/2 +
      penalty*(Real.log (P.width x a)-Real.log t) := by
  intro t
  rw [value,P.inserted_slack]
  change ridgeSq P.l y/2 +
      barrier P.l (attach P.M a) (extend P.ρ (P.width x a)) (extend (P.s y) t) +
      cap P.U P.A (P.h y) = _
  rw [value,barrier,barrier,slack_attach,volume_attach P.hl,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,extend,Sum.elim_inl,Sum.elim_inr,mat]
  ring

theorem insert_gain (ha : a ≠ 0) (hx : P.good x) (hy : (P.insert x a ha).ok y) :
    P.value x + gain ≤ (P.insert x a ha).value y := by
  have hy' : P.ok y := ⟨fun i => hy.1 (.inl i),hy.2⟩
  let t := P.width x a + a ⬝ᵥ (y-x)
  have ht := hy.1 (.inr ())
  rw [P.inserted_slack] at ht
  change 0 < t at ht
  have hρ := P.width_pos x a ha
  have he : Real.log t - Real.log (P.width x a) ≤ P.dist x y/1024 := by
    rw [← Real.log_div ht.ne' hρ.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ht hρ)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hρ]
    unfold t
    linarith only [P.dot_bound x y a]
  have hl := mul_le_mul_of_nonneg_left he (by norm_num [penalty] : 0 ≤ penalty)
  have hg := P.growth x y hx hy'
  rw [P.inserted_value]
  change _ ≤ P.value y + Real.log (1+quad (P.mat y) (scaled a t))/2 +
      penalty*(Real.log (P.width x a)-Real.log t)
  rcases le_total (P.dist x y) (1/2) with hd|hd
  · have hh : t ≤ 2*P.width x a := by
      unfold t
      linarith only [P.dot_bound x y a,hρ,mul_le_mul_of_nonneg_left hd hρ.le]
    have hc := P.charge x y a hx.1 hy' hd ht hh
    have hu := hx.2 y hy'
    unfold penalty gain tol at *
    linarith only [hc,hu,hl,hd]
  · have hh := far hd hg
    have hc := Real.log_nonneg (le_add_of_nonneg_right
      (quad_nonneg (P.posdef y) (scaled a t)) : (1:ℝ) ≤ 1 + _)
    linarith only [hh,hc,hl]

theorem for_comparison (hs : ∀ i, P.ρ i ≤ P.s y i) :
    P.value y ≤ ridgeSq P.l y/2 + volume P.l (slackRows P.M (P.s y)) + cap P.U P.A (P.h y) := by
  have he : (∑ i, (Real.log (P.ρ i)-Real.log (P.s y i))) ≤ 0 :=
    Finset.sum_nonpos fun i _ => sub_nonpos.mpr (Real.log_le_log (P.hρ i) (hs i))
  have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ penalty by norm_num [penalty]) he
  unfold value barrier
  linarith only [hm]

end Data
end Feasibility.Free
