import Feasibility.SurvivorGraph

/-!
# Precision regimes in the fixed-map model

At high precision the joint cubic bound requires no hypothesis on Q.
The scalar bound uses the call budget. Both take the geometric data
of BlockWitness.Inputs. The low-precision result is independent of
those data and gives strict failure of every fixed cubic constant.
-/
noncomputable section
namespace Feasibility.Survivors
open MeasureTheory BlockWitness FixedReplay Real

variable {d n r N h p c : ℕ} {l α A : ℝ}
  {S M Ω Y : Type*} [MeasurableSpace M] [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace (Fin (r+1) → Ω)] [TopologicalSpace Y]
  {μ : Measure M} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {step : S → Action (Vec n) S} {start : S}
  {T : M → Mat d} {b : Ω → Vec d} {Z : ZeroFamily d (r+1) h p c}

/-- The unrestricted-call column at high precision on a fixed ball. -/
theorem cubic_joint (hn : 192 ≤ n) (hl : (n:ℝ) ≤ l) (hα : 0 < α)
    (hsize : 8 ≤ α*n) (hr : r+1 = n/4) (hm : ∀ u, SmallMatrix (T u))
    (I : Inputs Y μ ν T b
      (fun u => OneCut step (padded n (T u)) centroid (exp (-l)) l (r+1) (calls d l α)) N Z)
    (hs : Correct step start (Allowed n l) (exp (-l)))
    (ht : Terminates step start (Allowed n l) (exp (-l))) :
    ∃ (u : M) (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      z ∈ padded n (T u) '' cube d ∧ Allowed n l z ∧ Valid O z (exp (-l)) ∧
      step (run step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-l) ∧
      α/32768 * (n:ℝ)^3 * log (n / exp (-l)) ≤
        ((run step O start k).2.1:ℝ) + (n:ℝ)*(run step O start k).2.2 := by
  obtain ⟨_,hdn,hnd,hlarge,hj,hq⟩ := high_precision hn hl hα hsize hr I.dim
  have hn0 : 0 < n := by omega
  obtain ⟨u,z,O,k,w,hz,hz',hv,ho,hw,hwork⟩ :=
    graph_charge hn0 hdn hnd hlarge hα hj hq hm I hs ht
  refine ⟨u,z,O,k,w,hz,hz',hv,ho,hw,le_trans ?_ hwork⟩
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn0
  rw [min_eq_left hl,log_div hp.ne' (exp_pos _).ne',log_exp,sub_neg_eq_add]
  have h : log n ≤ l := by linarith only [log_le_sub_one_of_pos hp, hl]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ α * (n:ℝ)^3 by positivity)]

/-- The budgeted-call column, including intermediate precision. -/
theorem graph_scalar (hn : 0 < n) (hdn : d ≤ n) (hnd : (n:ℝ)/4 ≤ d)
    (hl : 8 * (log d + 6) ≤ l) (hα : 0 < α)
    (hj : 2 ≤ (d:ℝ)*l/64) (hq : 2 ≤ α*min (d:ℝ) l)
    (hm : ∀ u, SmallMatrix (T u))
    (I : Inputs Y μ ν T b
      (fun u => OneCut step (padded n (T u)) centroid (exp (-l)) l (r+1) (calls d l α)) N Z)
    (hs : Correct step start (Allowed n l) (exp (-l)))
    (ht : Terminates step start (Allowed n l) (exp (-l)))
    (ha : 0 ≤ A) (hbudget : 4*A ≤ α/16384 * min (n:ℝ) l)
    (hcap : ∀ z, Allowed n l z → ∀ O, Valid O z (exp (-l)) → ∀ k w,
      step (run step O start k).1 = .output w →
      ((run step O start k).2.2:ℝ) ≤ A * n * log (n / exp (-l))) :
    ∃ (u : M) (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      z ∈ padded n (T u) '' cube d ∧ Allowed n l z ∧ Valid O z (exp (-l)) ∧
      step (run step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-l) ∧
      α/32768 * (n:ℝ)^2 * l * min (n:ℝ) l ≤ ((run step O start k).2.1:ℝ) := by
  obtain ⟨u,z,O,k,w,hz,hz',hv,ho,hw,hwork⟩ :=
    graph_charge hn hdn hnd hl hα hj hq hm I hs ht
  refine ⟨u,z,O,k,w,hz,hz',hv,ho,hw,?_⟩
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := I.dim; omega)
  have hlog : log n ≤ l := by
    have h := log_le_log hn0 (show (n:ℝ) ≤ 4*d by linarith only [hnd])
    rw [log_mul (by norm_num) (by linarith : (d:ℝ) ≠ 0)] at h
    linarith only [h,hl,log_nonneg hd,log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have hc := hcap _ hz' _ hv _ _ ho
  rw [log_div hn0.ne' (exp_pos _).ne',log_exp,sub_neg_eq_add] at hc
  have hl' : 0 < l := by linarith only [hl, log_nonneg hd]
  linarith only [Charges.scalar_rate hn0 hl' ha hlog hbudget hc hwork]

end Feasibility.Survivors

namespace Feasibility.BlockPrecision
open FixedReplay Filter Real

/-- Any proposed positive cubic constant fails uniformly for the
diverging ratio 1 + √(log n), even counting the queries at cost n. -/
theorem below_cubic {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {R ε : ℝ}, 0 < ε → R / ε = ratio n →
      ∀ {K : Set (Space n)} {O : Table (Space n)}, InBox K R → Oracle O K →
        Correct K ε (solve O R ε) ∧
        ((solve O R ε).Q : ℝ) ≤ 2 * n * log (n * (R / ε)) ∧
        ((solve O R ε).T : ℝ) + n * (solve O R ε).Q <
          a * (n:ℝ)^3 * log (n * (R / ε)) := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (14/a))] with n hn hlarge
  intro R ε hε hr K O hk ho
  obtain ⟨hq,ht⟩ := solve_cost O hn hr
  refine ⟨solve_correct hε hk ho,hq,ht.trans_lt ?_⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < log (n * (R/ε)) := by
    apply log_pos
    rw [hr,ratio,mul_add,mul_one]
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sqrt_nonneg (log n))]
  have h : 14 < (n:ℝ)*a := (div_lt_iff₀ ha).mp hlarge
  apply mul_lt_mul_of_pos_right _ hlog
  linarith only [mul_lt_mul_of_pos_right h (show 0 < (n:ℝ)^2 by positivity)]

end Feasibility.BlockPrecision
