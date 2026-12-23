import Feasibility.BallSeparation
import Feasibility.SimulationBoxSmall

/-!
# Box lower bound on exact closed balls

Use the same packing estimates as the two box constructions, but restrict
the adversary throughout to a fixed oracle for one closed radius-r ball.
The public box walls are unnecessary because all balls are contained in
the box. For every packing only the original threshold rejections are
used in the edge argument.
-/

noncomputable section
namespace Feasibility.Separation.Ball.Box
open Edges MeasureTheory
open Feasibility.Separation.Box (inside blockTests location location_inside block_ball)
open scoped RealInnerProductSpace Classical

variable {m k n : ℕ} {R r Q : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → Program (E n)}

theorem valid {z : E n} {o : E n → Option (E n)} (h : Exact z r o)
    (hz : inside (R-r) z) : Separation.Box.Valid R r o := by
  refine ⟨?_,?_,⟨z,fun x hx => (h.accept x).mpr hx⟩,?_,h.measurable⟩
  · rw [h.region]
    exact convex_closedBall _ _
  · intro x hx i
    have hu := (PiLp.norm_apply_le (x-z) i).trans ((h.accept x).mp hx)
    rw [PiLp.sub_apply,Real.norm_eq_abs] at hu
    have he := abs_add_le (x i - z i) (z i)
    rw [sub_add_cancel] at he
    linarith only [hu,hz i,he]
  · intro x a hx
    obtain ⟨hu,hh⟩ := h.reject x a hx
    exact ⟨hu,fun y hy => (hh _ ((h.accept y).mp hy)).le⟩

omit [IsProbabilityMeasure μ] in
theorem of_general (hp : Separation.Box.Solves μ p R r Q) : Solves μ p (inside (R-r)) r Q :=
  fun _ hz _ ho => hp _ (valid ho hz)

theorem large_count (hr : 0 < r) (S : ℕ) (hS : r*4^S ≤ R-r) (hp : Solves μ p (inside (R-r)) r Q) :
    (n:ℝ)*S ≤ 6*(1+Q) := by
  let e := Function.Embedding.refl (Fin n)
  have hc (w : Bits n S) : inside (R-r) (center e r w) := by
    intro i
    change |center e r w (e i)| ≤ R-r
    rw [center_eval]
    have hn := nested hr w i (Nat.zero_le S) le_rfl
    simp only [mid,sub_zero,radius,Nat.sub_self,pow_zero,mul_one,Nat.sub_zero] at hn
    linarith
  have hh := Ball.count (tests e hr S) (center e r) hr hc (fun w x => ball e hr w x) hp
  simpa only [Idx,Fintype.card_lex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    mul_comm (S:ℝ)] using hh

open Profile

theorem large (hr : 0 < r) (h : 4 ≤ (R-r)/r) (hp : Solves μ p (inside (R-r)) r Q) (hQ : 0 ≤ Q) :
    1 + (n:ℝ) * Real.log (1 + ((R-r)/r)^2) ≤ 193*(1+Q) := by
  let a := (R-r)/r
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ)<4)
  have hex : ∃ t : ℕ, a < 4^t := ⟨l,hl⟩
  let S := Nat.find hex - 1
  have hF : a < 4^Nat.find hex := Nat.find_spec hex
  have hf : 1 < Nat.find hex := by
    by_contra! h'
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h'
    rw [pow_one] at hh
    exact (not_lt_of_ge h) (hF.trans_le hh)
  have hs : 1 ≤ S := by unfold S; omega
  have hs' : (1:ℝ) ≤ S := by exact_mod_cast hs
  have hlo : (4:ℝ)^S ≤ a := le_of_not_gt (Nat.find_min hex (by unfold S; omega))
  have hc := large_count hr S ((mul_comm _ _).trans_le ((le_div_iff₀ hr).mp hlo)) hp
  rw [show Nat.find hex = S+1 by unfold S; omega] at hF
  have hu : a^2 ≤ (16:ℝ)^(S+1) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ a from le_trans (by norm_num) h) hF.le 2
    rwa [← pow_mul,mul_comm (S+1),pow_mul,show (4:ℝ)^2=16 by norm_num] at hh
  have hlog := Real.log_le_log (by positivity : 0 < 1+a^2)
      (show 1+a^2 ≤ 2*16^(S+1) by linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤16) (n:=S+1)])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one] at hlog
  have h16 : Real.log 16 ≤ 15 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h' : Real.log (1+a^2) ≤ 32*S := by
    linarith [mul_le_mul_of_nonneg_left h16 (by positivity : 0 ≤ (S:ℝ)+1)]
  change 1 + (n:ℝ) * Real.log (1+a^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) n),hc,hQ]

theorem small_count (hk : 0 < k) (hr : 0 < r) (hR : r ≤ R)
    (hb : 2*r ≤ Real.sqrt k * (R-r)) (hm : m*k ≤ n) (hp : Solves μ p (inside (R-r)) r Q) :
    (m:ℝ) ≤ 6*(1+Q) := by
  let u := (finProdFinEquiv (m := m) (n := k)).toEmbedding.trans (Fin.castLEEmb hm)
  have hc := Ball.count (blockTests u hk hr) (location u (R-r)) hr
    (location_inside u (sub_nonneg.mpr hR)) (block_ball u hk hr hb) hp
  simpa only [Fintype.card_fin] using hc


theorem small (hr : 0 < r) (hR : r < R) (h : (R-r)/r ≤ 4)
    (hp : Solves μ p (inside (R-r)) r Q) (hQ : 0 ≤ Q) :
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
    (hp : Solves μ p (inside (R-r)) r Q) (hQ : 0 ≤ Q) :
    1 + (n:ℝ) * Real.log (1 + ((R-r)/r)^2) ≤ 193*(1+Q) := by
  rcases hR.eq_or_lt with he|ht
  · rw [he,sub_self,zero_div,zero_pow (by decide : 2 ≠ 0),add_zero,Real.log_one,
      mul_zero,add_zero]
    linarith
  rcases le_total ((R-r)/r) 4 with h|h
  · exact small hr ht h hp hQ
  · exact large hr h hp hQ

end Feasibility.Separation.Ball.Box
