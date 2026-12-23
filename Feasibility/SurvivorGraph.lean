import Feasibility.SurvivorCubic
import Feasibility.BlockLimit
import Feasibility.SurvivorBisect
import Feasibility.BlockReduction
import Feasibility.BlockPrecision

/-!
# Padded graph instances in the unit box

The sampled matrix T represents the transpose of M. A row of M is a
column of T. Even the weaker entry bound 1/d suffices for containment.
The final implication uses the primitive geometric inputs of the
trial reduction and no assumption on the total cost of a transcript.
-/

noncomputable section
namespace Feasibility.Survivors
open MeasureTheory BlockWitness FixedReplay Real

variable {d n r N h p c : ℕ} {l α A : ℝ}

/-- Multiplicative Brunn–Minkowski from volume dissection and compact limits. -/
theorem brunn_minkowski (d : ℕ) : MultiplicativeBM d :=
  Dissection.passage (Dissection.subdivide d)

/-- In particular, the actual centroid supplies the needed central halfspace depth. -/
theorem central_depth (d : ℕ) : Depth (centroid (d := d)) :=
  depth_centroid (brunn_minkowski d)

/-- All volume and finite-support obligations are discharged by the local cut result. -/
theorem centroid_blocks {X S : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {step : S → Action X S} {embed : Space d → X} {m q : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hm : 2*m = d) (hl : 8 * (Real.log d + 6) ≤ l)
    (hcut : ∀ R, OneCut step embed centroid ε l m q R) :
    HardBlocks step ε (blocks d l) (d*q) q (Live embed) :=
  hard_blocks hd hm hl (central_depth d) hcut

def SmallMatrix (T : Mat d) :=
  ∀ i j, |T (EuclideanSpace.single i 1) j| ≤ 1 / (d:ℝ)

def padded (n : ℕ) (T : Mat d) (x : Space d) : Vec n :=
  (WithLp.equiv 2 _).symm fun j =>
    if ha : j.val < d then x ⟨j.val,ha⟩ else
    if hb : j.val-d < d then
      ∑ i, T (EuclideanSpace.single ⟨j.val-d,hb⟩ 1) i * x i
    else 0

def Allowed (n : ℕ) (l : ℝ) (z : Vec n) :=
  BlockPrecision.InBox {y | ‖y-z‖ ≤ exp (-l)} 1

theorem padded_mem (n : ℕ) {T : Mat d} (ht : SmallMatrix T) (hd : 1 ≤ d)
    {z : Space d} (hz : z ∈ cube d) (j : Fin n) : |padded n T z j| ≤ 1/4 := by
  have hx (i) : |z i| ≤ 1/4 := abs_le.mpr ⟨by
    have : -1/4 ≤ z i := hz.1 i
    linarith, hz.2 i⟩
  have he (j : Fin d) : |∑ i, T (EuclideanSpace.single j 1) i * z i| ≤ 1/4 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    calc
      _ ≤ ∑ _i : Fin d, 1 / (d:ℝ) * (1/4) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (ht j i) (hx i) (abs_nonneg _) (by positivity)
      _ = 1/4 := by simp; field_simp
  change |(if ha : j.val < d then z ⟨j.val,ha⟩ else
    if hb : j.val-d < d then
      ∑ i, T (EuclideanSpace.single ⟨j.val-d,hb⟩ 1) i * z i
    else 0)| ≤ 1/4
  split
  · exact hx _
  · split
    · exact he _
    · norm_num

theorem graph_allowed (n : ℕ) {T : Mat d} (ht : SmallMatrix T) (hd : 1 ≤ d)
    (hl : 1 ≤ l) (z : Space d) (hz : z ∈ cube d) : Allowed n l (padded n T z) := by
  intro y hy j
  have hm : |y j - padded n T z j| ≤ exp (-l) := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (y-padded n T z) j).trans hy
  have hε : exp (-l) ≤ 1/2 := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos l) (by norm_num)).mpr (by linarith [add_one_le_exp l])
  linarith only [abs_sub_abs_le_abs_sub (y j) (padded n T z j),hm,padded_mem n ht hd hz j,hε]

variable {S M Ω Y : Type*} [MeasurableSpace M] [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace (Fin (r+1) → Ω)] [TopologicalSpace Y]
  {μ : Measure M} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {step : S → Action (Vec n) S} {start : S}
  {T : M → Mat d} {b : Ω → Vec d} {Z : ZeroFamily d (r+1) h p c}

/-- The full chain from the path and grid inputs to a hard fixed ball
at precision l ≥ n. The step function itself is deterministic. -/
theorem graph_cubic (hn : 192 ≤ n) (hl : (n:ℝ) ≤ l) (hα : 0 < α) (ha : 0 < A)
    (hsize : 8 ≤ α*n) (hbudget : 4*A ≤ α/16384 * n) (hr : r+1 = n/4)
    (hm : ∀ u, SmallMatrix (T u))
    (I : Inputs Y μ ν T b
      (fun u => OneCut step (padded n (T u)) centroid (exp (-l)) l (r+1) (calls d l α)) N Z)
    (hs : Correct step start (Allowed n l) (exp (-l)))
    (ht : Terminates step start (Allowed n l) (exp (-l)))
    (hq : ∀ z, Allowed n l z → ∀ O, Valid O z (exp (-l)) → ∀ k w,
      step (run step O start k).1 = .output w →
      ((run step O start k).2.2:ℝ) ≤ A * n * log (n / exp (-l))) :
    ∃ (u : M) (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      z ∈ padded n (T u) '' cube d ∧ Allowed n l z ∧ Valid O z (exp (-l)) ∧
      step (run step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-l) ∧
      α/65536 * (n:ℝ)^3 * log (n / exp (-l)) ≤ ((run step O start k).2.1:ℝ) ∧
      α/(65536*A) * (n:ℝ)^2 * (run step O start k).2.2 ≤ ((run step O start k).2.1:ℝ) := by
  have hd : 1 ≤ d := by have := I.dim; omega
  have hl' : 1 ≤ l := (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)).trans hl
  obtain ⟨u,z,O,k,w,hz,hz',hv,ho,hw,hwork⟩ := deterministic_cubic
    hn hl hα ha.le hsize hbudget hr I.dim (fun u => graph_allowed n (hm u) hd hl')
    (central_depth d) I.toEstimates hs ht hq
  refine ⟨u,z,O,k,w,hz,hz',hv,ho,hw,hwork,?_⟩
  refine le_trans ?_ hwork
  have h := mul_le_mul_of_nonneg_left (hq _ hz' _ hv _ _ ho)
    (show 0 ≤ α/(65536*A) * (n:ℝ)^2 by positivity)
  refine h.trans_eq ?_
  field_simp
  ring


/-- Intermediate-precision version. No query cap or comparison of the
log precision with n is needed for this joint charge. -/
theorem graph_charge (hn : 0 < n) (hdn : d ≤ n) (hnd : (n:ℝ)/4 ≤ d)
    (hl : 8 * (log d + 6) ≤ l) (hα : 0 < α)
    (hj : 2 ≤ (d:ℝ)*l/64) (hq : 2 ≤ α*min (d:ℝ) l)
    (hm : ∀ u, SmallMatrix (T u))
    (I : Inputs Y μ ν T b
      (fun u => OneCut step (padded n (T u)) centroid (exp (-l)) l (r+1) (calls d l α)) N Z)
    (hs : Correct step start (Allowed n l) (exp (-l)))
    (ht : Terminates step start (Allowed n l) (exp (-l))) :
    ∃ (u : M) (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      z ∈ padded n (T u) '' cube d ∧ Allowed n l z ∧ Valid O z (exp (-l)) ∧
      step (run step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-l) ∧
      α/16384 * (n:ℝ)^2 * l * min (n:ℝ) l ≤
        ((run step O start k).2.1:ℝ) + (n:ℝ)*(run step O start k).2.2 := by
  have hd : 1 ≤ d := by have := I.dim; omega
  have hl' : 1 ≤ l := by linarith only [hl,log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)]
  obtain ⟨u,hu⟩ := all_states I.toEstimates
  exact ⟨u, fixed_charge hn hd I.dim.symm hdn hnd hl hα hj hq (exp_pos _).le
    (graph_allowed n (hm u) hd hl') (central_depth d) hu hs ht⟩

end Feasibility.Survivors
