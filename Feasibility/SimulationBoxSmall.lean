import Feasibility.SimulationBox

/-! # Near-boundary box lower bound by disjoint coordinate blocks -/
noncomputable section
namespace Feasibility.Separation.Box
open Edges Finset MeasureTheory
open scoped RealInnerProductSpace Classical

variable {m k n : ℕ} {R r : ℝ} (e : Fin m × Fin k ↪ Fin n)

def axis (i : Fin m) : E n :=
  ∑ j : Fin k, EuclideanSpace.single (e (i,j)) (1 / Real.sqrt (k:ℝ))

theorem axis_at (i : Fin m) (j : Fin k) :
    axis e i (e (i,j)) = 1 / Real.sqrt (k:ℝ) := by
  have hh (u : E n) : u (e (i,j)) = ⟪EuclideanSpace.single (e (i,j)) (1:ℝ),u⟫ := by
    simp [EuclideanSpace.inner_single_left]
  rw [hh (axis e i),axis,inner_sum]
  simp [EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,e.injective.eq_iff]

theorem unit_axis (hk : 0 < k) (i : Fin m) : ‖axis e i‖ = 1 := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; unfold axis
  rw [sum_inner]
  simp only [EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,axis_at,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sq,div_pow,one_pow,
    Real.sq_sqrt hp.le]
  field_simp

def location (b : ℝ) (w : World (Fin m)) : E n :=
  ∑ a : Fin m × Fin k, EuclideanSpace.single (e a) (b * sign (w a.1))

theorem coordinate (b : ℝ) (w : World (Fin m)) (a : Fin m × Fin k) :
    location e b w (e a) = b * sign (w a.1) := by
  have hh (u : E n) : u (e a) = ⟪EuclideanSpace.single (e a) (1:ℝ),u⟫ := by
    simp [EuclideanSpace.inner_single_left]
  rw [hh (location e b w),location,inner_sum]
  simp [EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,e.injective.eq_iff]

theorem location_inside {b : ℝ} (hb : 0 ≤ b) (w : World (Fin m)) :
    inside b (location e b w) := by
  intro i
  by_cases h : ∃ a, e a = i
  · obtain ⟨a,rfl⟩ := h
    rw [coordinate,abs_mul,abs_sign,mul_one,abs_of_nonneg hb]
  · have hh (u : E n) : u i = ⟪EuclideanSpace.single i (1:ℝ),u⟫ := by
      simp [EuclideanSpace.inner_single_left]
    rw [hh (location e b w),location,inner_sum]
    have hn (a) : e a ≠ i := not_exists.mp h a
    have hn' (a) : i ≠ e a := (hn a).symm
    simpa [EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,hn,hn'] using hb

def blockTests (hk : 0 < k) (hr : 0 < r) : Tests (Fin m) (E n) where
  a w i := sign (w i) • axis e i
  d _ _ := r
  unit w i := by rw [norm_smul,Real.norm_eq_abs,abs_sign,unit_axis e hk,one_mul]
  past w i j h := by simp [toggle,h.ne]
  incompatible w i x h := by
    have he : toggle i w i = !(w i) := by simp [toggle]
    rw [he,neg_sign,neg_smul,inner_neg_left]
    linarith

theorem projection (hk : 0 < k) (b : ℝ) (w : World (Fin m)) (i : Fin m) :
    ⟪sign (w i) • axis e i,location e b w⟫ = Real.sqrt k * b := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hp
  have he : sign (w i)^2 = 1 := by rw [←sq_abs,abs_sign,one_pow]
  rw [real_inner_smul_left,axis,sum_inner]
  simp only [EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,coordinate,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  linear_combination (k:ℝ)*b*he - b * Real.sq_sqrt hp.le

theorem block_ball (hk : 0 < k) (hr : 0 < r) (hb : 2*r ≤ Real.sqrt k * (R-r))
    (w : World (Fin m)) (x : E n) (hx : ‖x - location e (R-r) w‖ ≤ r) :
    x ∈ (blockTests e hk hr).region w := by
  intro i
  let T := blockTests e hk hr
  let c := location e (R-r) w
  have he := real_inner_le_norm (T.a w i) (c-x)
  rw [inner_sub_right,T.unit,one_mul,norm_sub_rev] at he
  have hp : ⟪T.a w i,c⟫ = Real.sqrt k * (R-r) := projection e hk (R-r) w i
  change r ≤ ⟪T.a w i,x⟫
  change ‖x-c‖ ≤ r at hx
  linarith only [hb,hp,hx,he]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : ℝ} {p : Ω → Program (E n)}

theorem small_count (hk : 0 < k) (hr : 0 < r) (hR : r ≤ R)
    (hb : 2*r ≤ Real.sqrt k * (R-r)) (hm : m*k ≤ n) (hp : Solves μ p R r Q) :
    (m:ℝ) ≤ 6*(1+Q) := by
  let u := (finProdFinEquiv (m := m) (n := k)).toEmbedding.trans (Fin.castLEEmb hm)
  have hc := count (blockTests u hk hr) (location u (R-r))
    (location_inside u (sub_nonneg.mpr hR)) (block_ball u hk hr hb) hp
  simpa only [Fintype.card_fin] using hc


theorem small (hr : 0 < r) (hR : r < R) (h : (R-r)/r ≤ 4)
    (hp : Solves μ p R r Q) (hQ : 0 ≤ Q) :
    1 + (n:ℝ) * Real.log (1 + ((R-r)/r)^2) ≤ 193*(1+Q) := by
  let a := (R-r)/r
  have ha : 0 < a := div_pos (sub_pos.mpr hR) hr
  let k := ⌈4/a^2⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let m := ⌊(n:ℝ)/k⌋₊
  have hm : m*k ≤ n := by
    have hu : (m:ℝ) * k ≤ n := (le_div_iff₀ hk').mp (Nat.floor_le (by positivity))
    exact_mod_cast hu
  have hdim : (n:ℝ) < ((m:ℝ)+1)*k := (div_lt_iff₀ hk').mp (Nat.lt_floor_add_one _)
  have hlo : 4 ≤ (k:ℝ) * a^2 :=
    (div_le_iff₀ (by positivity : 0 < a^2)).mp (Nat.le_ceil _)
  have hup : (k:ℝ) * a^2 ≤ 20 := by
    have hu : (k:ℝ) < 4 / a^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hv := (lt_div_iff₀ (by positivity : 0 < a^2)).mp
      (show (k:ℝ)-1 < 4/a^2 by linarith)
    have hw : a^2 ≤ 4^2 := pow_le_pow_left₀ ha.le h _
    linarith
  have hsize : 2*r ≤ Real.sqrt k * (R-r) := by
    have hu : 2 ≤ Real.sqrt k * a := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt hk'.le]
      norm_num
      exact hlo
    unfold a at hu
    rw [← mul_div_assoc,le_div_iff₀ hr] at hu
    exact hu
  have hc := small_count hk hr hR.le hsize hm hp
  have hlog : Real.log (1+a^2) ≤ a^2 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+a^2 by positivity)]
  have he : (n:ℝ) * Real.log (1+a^2) ≤ ((m:ℝ)+1) * 20 := by
    apply (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_right hdim.le (sq_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hup (by positivity)
  change 1 + (n:ℝ) * Real.log (1+a^2) ≤ _
  linarith only [he,hc,hQ]

/-- The box separation lower profile, including r=R and arbitrarily
narrow gaps. In the block regime m may even vanish. -/
theorem query_lower (hr : 0 < r) (hR : r ≤ R)
    (hp : Solves μ p R r Q) (hQ : 0 ≤ Q) :
    1 + (n:ℝ) * Real.log (1 + ((R-r)/r)^2) ≤ 193*(1+Q) := by
  rcases hR.eq_or_lt with he|ht
  · rw [he,sub_self,zero_div,zero_pow (by decide : 2 ≠ 0),add_zero,Real.log_one,
      mul_zero,add_zero]
    linarith
  rcases le_total ((R-r)/r) 4 with h|h
  · exact small hr ht h hp hQ
  · exact large hr h hp hQ

end Feasibility.Separation.Box
