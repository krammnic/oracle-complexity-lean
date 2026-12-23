import Feasibility.ScalarBall

/-! # The charge forced by queries alone, including complete offsets
This baseline is uniform over all box sizes. It is independent of the
stronger semialgebraic arithmetic estimates in Appendices E and F. -/
noncomputable section
namespace Feasibility.ScalarTrace.Box
open FixedReplay Edges MeasureTheory Separation
open Feasibility.Separation.Box (inside blockTests location location_inside block_ball)
open scoped RealInnerProductSpace Classical

variable {m k n : ℕ} {R r W : ℝ} {Ω S : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {step : Ω → S → Action (E n) S} {start : Ω → S}

theorem large_count (hn : 0 < n) (hr : 0 < r) (S : ℕ) (hS : r*4^S ≤ R-r) (hp : Budget μ step start (inside (R-r)) n r W) :
    (n:ℝ)*S ≤ 6*(1+W/n) := by
  let e := Function.Embedding.refl (Fin n)
  have hc (w : Bits n S) : inside (R-r) (center e r w) := by
    intro i
    change |center e r w (e i)| ≤ R-r
    rw [center_eval]
    have hn := nested hr w i (Nat.zero_le S) le_rfl
    simp only [mid,sub_zero,radius,Nat.sub_self,pow_zero,mul_one,Nat.sub_zero] at hn
    linarith
  have hh := ScalarTrace.count (tests e hr S) (center e r) hn hr hc (fun w x => ball e hr w x) hp
  simpa only [Idx,Fintype.card_lex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    mul_comm (S:ℝ)] using hh

open Profile

theorem large (hn : 0 < n) (hr : 0 < r) (h : 4 ≤ (R-r)/r) (hp : Budget μ step start (inside (R-r)) n r W) (hQ : 0 ≤ W/n) :
    1 + (n:ℝ) * Real.log (1 + ((R-r)/r)^2) ≤ 193*(1+W/n) := by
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
  have hc := large_count hn hr S ((mul_comm _ _).trans_le ((le_div_iff₀ hr).mp hlo)) hp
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

theorem small_count (hk : 0 < k) (hn : 0 < n) (hr : 0 < r) (hR : r ≤ R)
    (hb : 2*r ≤ Real.sqrt k * (R-r)) (hm : m*k ≤ n) (hp : Budget μ step start (inside (R-r)) n r W) :
    (m:ℝ) ≤ 6*(1+W/n) := by
  let u := (finProdFinEquiv (m := m) (n := k)).toEmbedding.trans (Fin.castLEEmb hm)
  have hc := ScalarTrace.count (blockTests u hk hr) (location u (R-r)) hn hr
    (location_inside u (sub_nonneg.mpr hR)) (block_ball u hk hr hb) hp
  simpa only [Fintype.card_fin] using hc


theorem small (hn : 0 < n) (hr : 0 < r) (hR : r < R) (h : (R-r)/r ≤ 4)
    (hp : Budget μ step start (inside (R-r)) n r W) (hQ : 0 ≤ W/n) :
    1 + (n:ℝ) * Real.log (1 + ((R-r)/r)^2) ≤ 193*(1+W/n) := by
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
  have hc := small_count hk hn hr hR.le hsize hm hp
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
theorem normalized (hn : 0 < n) (hr : 0 < r) (hR : r ≤ R)
    (hp : Budget μ step start (inside (R-r)) n r W) (hQ : 0 ≤ W/n) :
    1 + (n:ℝ) * Real.log (1 + ((R-r)/r)^2) ≤ 193*(1+W/n) := by
  rcases hR.eq_or_lt with he|ht
  · rw [he,sub_self,zero_div,zero_pow (by decide : 2 ≠ 0),add_zero,Real.log_one,
      mul_zero,add_zero]
    linarith
  rcases le_total ((R-r)/r) 4 with h|h
  · exact small hn hr ht h hp hQ
  · exact large hn hr h hp hQ


/-- Worst-case expected T + n Q on one fixed closed-ball map. -/
theorem work (hn : 0 < n) (hr : 0 < r) (hR : r ≤ R)
    (hp : Budget μ step start (inside (R-r)) n r W) (hW : 0 ≤ W) :
    n + (n:ℝ)^2*Real.log (1+((R-r)/r)^2) ≤ 193*(n+W) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left (normalized hn hr hR hp (by positivity)) hn'.le
  rw [← mul_assoc (n:ℝ) 193 _,mul_comm (n:ℝ) 193,mul_assoc (193:ℝ),mul_add (n:ℝ) 1 (W/n),
    mul_div_cancel₀ _ hn'.ne'] at h
  linarith only [h]

/-- At sufficiently high precision the additive n can be removed. -/
theorem precision (hn : 600 ≤ n) (hr : 0 < r) (hR : 3*r ≤ R)
    (hp : Budget μ step start (inside (R-r)) n r W) (hW : 0 ≤ W) :
    (n:ℝ)^2 * Real.log (R/r) ≤ 386*W := by
  have hn' : (600:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 3 ≤ R/r := (le_div_iff₀ hr).mpr hR
  have hx : 1 + ((R-r)/r)^2 ≥ R/r := by
    rw [sub_div,div_self hr.ne']
    nlinarith
  have hlog := Real.log_le_log (by linarith : 0 < R/r) hx
  have hmin : 2/3 ≤ Real.log (R/r) := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<3) hl
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(3:ℝ)⁻¹)
    rw [Real.log_inv] at h3
    linarith
  have hd : 600*n ≤ (n:ℝ)^2 := by nlinarith
  have hw := work (by omega) hr (by linarith) hp hW
  linarith only [hw,hd,mul_le_mul_of_nonneg_left hlog (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left hmin (sq_nonneg (n:ℝ)),Nat.cast_nonneg (α := ℝ) n]

end Feasibility.ScalarTrace.Box
