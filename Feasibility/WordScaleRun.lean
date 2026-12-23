import Feasibility.WordScale
import Feasibility.SurvivorPolynomial

/-!
# Fixed-oracle execution under a change of scale

Dilation maps a valid oracle for a unit box to a valid oracle for the
larger or smaller box. The original machine runs on this one oracle with
the same states and the same two counters as the normalized machine.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.ScaleBox
open FixedReplay BlockWitness Real
open scoped RealInnerProductSpace
variable {n k : ℕ} {S : Type*} {s : S} {R A ε ℓ : ℝ} {z w : Vec n}
    {f : S → Action (Vec n) S} {O : Table (Vec n)}

def Box (n : ℕ) (R ε : ℝ) (z : Vec n) :=
  BlockPrecision.InBox {y | ‖y-z‖ ≤ ε} R

def Budget (f : S → Action (Vec n) S) (s : S) (A R ε : ℝ) :=
  ∀ z, Box n R ε z → ∀ O, Valid O z ε → ∀ k w,
    f (run f O s k).1 = .output w → ((run f O s k).2.2:ℝ) ≤ A * n * log (n*R/ε)

def oracle (R : ℝ) (O : Table (Vec n)) : Table (Vec n) :=
  fun w => (O (R⁻¹ • w)).map (scaleCut R)

theorem ratio (hR : 0 < R) (x ε : ℝ) : x*R/(R*ε) = x/ε := by
  rw [mul_comm x,mul_div_mul_left _ _ hR.ne']

theorem splitPoint (hR : 0 < R) (w : Vec n) : ∃ v, w = R • v :=
  ⟨R⁻¹ • w,(smul_inv_smul₀ hR.ne' w).symm⟩

theorem dist_iff (hR : 0 < R) {w z : Vec n} :
    ‖R • w - R • z‖ ≤ R*ε ↔ ‖w-z‖ ≤ ε := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  exact ⟨fun h => le_of_mul_le_mul_left h hR,fun h => mul_le_mul_of_nonneg_left h hR.le⟩

theorem dist (hR : 0 < R) (hw : ‖w-z‖ ≤ ε) : ‖R • w - R • z‖ ≤ R*ε :=
  (dist_iff hR).mpr hw

theorem box (hR : 0 < R) (hz : Allowed n ℓ z) : Box n R (R*exp (-ℓ)) (R • z) := by
  intro w hw i
  obtain ⟨v,rfl⟩ := splitPoint hR w
  have h := mul_le_mul_of_nonneg_left (hz v ((dist_iff hR).mp hw) i) hR.le
  simpa only [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hR,mul_one] using h

theorem valid (hR : 0 < R) (hv : Valid O z ε) :
    Valid (oracle R O) (R • z) (R*ε) := by
  intro w
  obtain ⟨v,rfl⟩ := splitPoint hR w
  have ht := hv v
  rw [oracle,inv_smul_smul₀ hR.ne']
  cases he : O v with
  | none =>
    rw [he] at ht
    exact dist hR ht
  | some c =>
    rw [he] at ht
    change Reject c v ∧ Covers c z ε at ht
    change Reject (scaleCut R c) (R • v) ∧ Covers (scaleCut R c) (R • z) (R*ε)
    refine ⟨?_,?_⟩
    · change R*c.b < ⟪c.a,R • v⟫
      rw [real_inner_smul_right]
      exact mul_lt_mul_of_pos_left ht.1 hR
    · intro y hy
      obtain ⟨u,rfl⟩ := splitPoint hR y
      change ⟪c.a,R • u⟫ ≤ R*c.b
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (ht.2 u ((dist_iff hR).mp hy)) hR.le

theorem advance_eq (R : ℝ) (f : S → Action (Vec n) S) (O : Table (Vec n)) (s : S) :
    advance (step R f) O s = advance f (oracle R O) s := by
  cases h : f s <;> simp [advance,step,h,oracle]

theorem run_eq (R : ℝ) (f : S → Action (Vec n) S) (O : Table (Vec n)) (s : S) (k : ℕ) :
    run (step R f) O s k = run f (oracle R O) s k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run,ih,advance_eq]

theorem output (hR : 0 < R) (ho : step R f (run (step R f) O s k).1 = .output w) :
    f (run f (oracle R O) s k).1 = .output (R • w) := by
  rw [run_eq,output_iff hR] at ho
  exact ho

theorem safe (hR : 0 < R) (hs : Safe (R • z) (R*ε) (f s)) :
    Safe z ε (step R f s) := by
  cases he : f s with
  | output w =>
    obtain ⟨v,rfl⟩ := splitPoint hR w
    rw [he] at hs
    rw [step,he]
    simp only [Safe,inv_smul_smul₀ hR.ne']
    exact (dist_iff hR).mp hs
  | _ => rw [he] at hs; rw [step,he]; exact hs

theorem correct (hR : 0 < R) (hc : Correct f s (Box n R (R*exp (-ℓ))) (R*exp (-ℓ))) :
    Correct (step R f) s (Allowed n ℓ) (exp (-ℓ)) := by
  intro z hz O hv k
  rw [run_eq]
  exact safe hR (hc _ (box hR hz) _ (valid hR hv) k)

theorem terminates (hR : 0 < R)
    (ht : Terminates f s (Box n R (R*exp (-ℓ))) (R*exp (-ℓ))) :
    Terminates (step R f) s (Allowed n ℓ) (exp (-ℓ)) := by
  intro z hz O hv
  obtain ⟨k,w,hw⟩ := ht _ (box hR hz) _ (valid hR hv)
  obtain ⟨v,rfl⟩ := splitPoint hR w
  exact ⟨k,v,by rw [run_eq,output_iff hR]; exact hw⟩

theorem cap (hR : 0 < R) (hc : Budget f s A R (R*exp (-ℓ))) :
    Cap (step R f) s A ℓ := by
  intro z hz O hv k w hw
  have h := hc _ (box hR hz) _ (valid hR hv) k _ (output hR hw)
  rw [ratio hR] at h
  rw [run_eq]
  exact h

end Feasibility.Survivors.Trial.ScaleBox
