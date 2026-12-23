import Feasibility.SurvivorRun
import Feasibility.BlockProbability

/-!
# Conditional deterministic high-precision scalar bound

This is the implication used in the discussion of the Jiang–Lee–Song–Wong
conjecture. The finite threshold and large-precision hypotheses are explicit.
The estimates for a failed trial, regular fibers and their covering numbers
must still be supplied for the scalar machine. This is a deterministic
statement and does not quantify over random tapes.
-/

noncomputable section
namespace Feasibility.Survivors
open MeasureTheory FixedReplay BlockWitness Real

variable {n d m : ℕ} {α A l : ℝ}

theorem high_precision (hn : 192 ≤ n) (hl : (n:ℝ) ≤ l) (hα : 0 < α)
    (hsize : 8 ≤ α*n) (hm : m = n/4) (hd : d = 2*m) :
    1 ≤ d ∧ d ≤ n ∧ (n:ℝ)/4 ≤ d ∧ 8*(log d + 6) ≤ l ∧
    2 ≤ (d:ℝ)*l/64 ∧ 2 ≤ α * min (d:ℝ) l := by
  have hd1 : 1 ≤ d := by omega
  have hdn : 2*(d:ℝ) ≤ n := by exact_mod_cast (show 2*d ≤ n by omega)
  have hnd : (n:ℝ) ≤ 4*d := by exact_mod_cast (show n ≤ 4*d by omega)
  have hn' : (192:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  refine ⟨hd1, by omega, by linarith,?_,?_,?_⟩
  · have h := log_le_sub_one_of_pos (show 0 < (d:ℝ)/8 by linarith)
    rw [log_div (by linarith) (by norm_num)] at h
    linarith only [h,hn',hdn,hl, log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]
  · linarith only [mul_le_mul_of_nonneg_right hd' (show 0 ≤ l by linarith),hn',hl]
  · rw [min_eq_left (by linarith : (d:ℝ) ≤ l)]
    linarith only [hsize,mul_le_mul_of_nonneg_left hnd hα.le]

theorem scalar_cubic {T Q : ℝ} (hn : 0 < (n:ℝ)) (hl : (n:ℝ) ≤ l)
    (hα : 0 < α) (ha : 0 ≤ A) (hsize : 4*A ≤ α/16384 * n)
    (hQ : Q ≤ A * n * log (n / exp (-l)))
    (hwork : α/16384 * (n:ℝ)^2 * l * min (n:ℝ) l ≤ T + (n:ℝ)*Q) :
    α/65536 * (n:ℝ)^3 * log (n / exp (-l)) ≤ T := by
  have he : log (n / exp (-l)) = log n + l := by
    rw [log_div hn.ne' (exp_pos _).ne', log_exp, sub_neg_eq_add]
  rw [he] at hQ ⊢
  have hlog : log n ≤ l := by linarith only [log_le_sub_one_of_pos hn,hl]
  have h := Charges.scalar_rate hn (hn.trans_le hl) ha hlog
    (by rwa [min_eq_left hl] : 4*A ≤ α/16384 * min (n:ℝ) l) hQ hwork
  rw [min_eq_left hl] at h
  linarith only [h, mul_le_mul_of_nonneg_left hlog (show 0 ≤ α * (n:ℝ)^3 by positivity)]

variable {X S M Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [MeasurableSpace M] [MeasurableSpace Ω] {μ : Measure M} {ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {step : S → Action X S} {start : S} {allowed : X → Prop}
  {embed : M → Space d → X} {center : Set (Space d) → Space d}

/-- A common exceptional-set estimate over the random matrix and
trial columns suffices. It precedes the choice of the machine state,
the candidate body and the next coordinate plane. -/
theorem deterministic_cubic {N : ℕ} {T : M → Mat d} {b : Ω → Fin m → Vec d}
    (hn : 192 ≤ n) (hl : (n:ℝ) ≤ l) (hα : 0 < α) (ha : 0 ≤ A)
    (hsize : 8 ≤ α*n) (hbudget : 4*A ≤ α/16384 * n)
    (hm : m = n/4) (hd : d = 2*m)
    (hallowed : ∀ u z, z ∈ cube d → allowed (embed u z)) (hc : Depth center)
    (htrial : Estimates μ ν T b
      (fun u => OneCut step (embed u) center (exp (-l)) l m (calls d l α)) N)
    (hs : Correct step start allowed (exp (-l))) (ht : Terminates step start allowed (exp (-l)))
    (hq : ∀ z, allowed z → ∀ O, Valid O z (exp (-l)) → ∀ k w,
      step (run step O start k).1 = .output w →
      ((run step O start k).2.2:ℝ) ≤ A * n * log (n / exp (-l))) :
    ∃ (u : M) (z : X) (O : Table X) (k : ℕ) (w : X),
      z ∈ embed u '' cube d ∧ allowed z ∧ Valid O z (exp (-l)) ∧
      step (run step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-l) ∧
      α/65536 * (n:ℝ)^3 * log (n / exp (-l)) ≤ ((run step O start k).2.1:ℝ) := by
  obtain ⟨u,hu⟩ := all_states htrial
  have hn0 : 0 < n := by omega
  obtain ⟨hd1,hdn,hnd,hlarge,hJ,hq'⟩ := high_precision hn hl hα hsize hm hd
  obtain ⟨z,O,k,w,hz,hz',hv,ho,hw,hwork⟩ := fixed_charge hn0 hd1 hd.symm hdn hnd
    hlarge hα hJ hq' (exp_pos _).le (hallowed u) hc hu hs ht
  exact ⟨u,z,O,k,w,hz,hz',hv,ho,hw,scalar_cubic (Nat.cast_pos.mpr hn0) hl hα ha hbudget
    (hq z hz' O hv k w ho) hwork⟩

end Feasibility.Survivors
