import Feasibility.WordAverage
import Feasibility.WordScaleGates
import Feasibility.WordScaleRun
import Feasibility.GateScaledRuns

/-!
# Deterministic high precision in an arbitrary box

The constants and dimension cutoffs are independent of the machine,
the initial advice, the actual library coefficients and both radii.
The only assumptions on a scalar transition are the finite outcome set
and membership of each branch graph in the library.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.WordMachine
open Gate BlockWitness FixedReplay Real
open ScaleBox (Box Budget)
variable {n a b m D r d q : ℕ} {K H ι : Type} {ℓ A R ε : ℝ}
  (M : WordMachine n a b K H ι) (lib : ι → Graph (Fin a) m D)
  [Fintype ι] {start : State K H}

theorem scaled_circuit (ha : 3 ≤ a) (hm : 2 ≤ m) (hD : 2 ≤ D)
    (hs : M.Recognized lib) (hR : 0 < R) (hd : 0 < d) (hn : n ≤ 4*d)
    (hq : q = blockCalls (cost ι a b m D) d ℓ) (r : ℕ) :
    CircuitRuns (ScaleBox.step R M.step) (Basic.extend lib ha hm hD) (cost ι a b m D) d r
      (Raw.traceSize n q ((q+d*q)+q*n)*a) (Raw.traceSize n q ((q+d*q)+q*n))
      (alternatives d q ((b+3)^(d*q+q)) ℓ) ℓ := by
  let B := Basic.extension lib ha hm hD
  refine scaled_runs B hd hn (by omega) (by omega) b ℓ hq ?_
  intro s
  obtain ⟨P,hP⟩ := M.lift.paths _ (M.lift_lib lib ha hm hD hs) s (d*q) q
  rw [M.lift_step] at hP
  exact ⟨_,ScaleBox.realize B R hR hP⟩

omit [Fintype ι] in
theorem eps (hR : 0 < R) (he : 0 < ε) : R*exp (-log (R/ε)) = ε := by
  rw [exp_neg,exp_log (div_pos hR he),inv_div]
  field_simp

/-- One hard closed ball in the box, with a single fixed separation
function. No upper bound on the number of calls is assumed. -/
theorem box_joint (ha : 3 ≤ a) (hm : 2 ≤ m) (hD : 2 ≤ D)
    (hs : M.Recognized lib) (hR : 0 < R) (he : 0 < ε)
    (hn : Cube.cutoff (Cube.allowance (budget (cost ι a b m D))) ≤ n)
    (hl : (n:ℝ) ≤ log (R/ε))
    (hc : Correct M.step start (Box n R ε) ε)
    (ht : Terminates M.step start (Box n R ε) ε) :
    ∃ (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      Box n R ε z ∧ Valid O z ε ∧
      M.step (run M.step O start k).1 = .output w ∧ ‖w-z‖ ≤ ε ∧
      alpha (cost ι a b m D)/32768 * (n:ℝ)^3 * log (n*R/ε) ≤
        ((run M.step O start k).2.1:ℝ) + (n:ℝ)*(run M.step O start k).2.2 := by
  have h : 192 ≤ n := threshold_large (C := budget (cost ι a b m D)) (A := 0)
    (circuitBudget_pos _) (max_le hn (by simp))
  let r := n/4-1
  let d := 2*(r+1)
  have hr : r+1 = n/4 := by unfold r; omega
  have hd : 0 < d := by unfold d; omega
  have hn' : n ≤ 4*d := by unfold d; omega
  have I := M.scaled_circuit lib ha hm hD hs hR hd hn' (ℓ := log (R/ε)) rfl (r+1)
  rw [← eps hR he] at hc ht ⊢
  obtain ⟨_,z,O,k,w,_,hz,hv,ho,hw,hwork⟩ :=
    I.joint hn hl hr rfl (ScaleBox.correct hR hc) (ScaleBox.terminates hR ht)
  refine ⟨R • z,ScaleBox.oracle R O,k,R • w,ScaleBox.box hR hz,ScaleBox.valid hR hv,
    ScaleBox.output hR ho,ScaleBox.dist hR hw,?_⟩
  rw [ScaleBox.ratio hR]
  rw [ScaleBox.run_eq] at hwork
  exact hwork

/-- The same run has positive query count, cubic total scalar cost,
and quadratic average scalar cost per oracle call. -/
theorem box_cubic (ha : 3 ≤ a) (hm : 2 ≤ m) (hD : 2 ≤ D)
    (hs : M.Recognized lib) (hA : 0 < A) (hR : 0 < R) (he : 0 < ε)
    (hn : threshold (budget (cost ι a b m D)) A ≤ n) (hl : (n:ℝ) ≤ log (R/ε))
    (hc : Correct M.step start (Box n R ε) ε)
    (ht : Terminates M.step start (Box n R ε) ε) (hq : Budget M.step start A R ε) :
    ∃ (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      Box n R ε z ∧ Valid O z ε ∧
      M.step (run M.step O start k).1 = .output w ∧ ‖w-z‖ ≤ ε ∧
      0 < (run M.step O start k).2.2 ∧
      alpha (cost ι a b m D)/65536 * (n:ℝ)^3 * log (n*R/ε) ≤
        ((run M.step O start k).2.1:ℝ) ∧
      alpha (cost ι a b m D)/(65536*A) * (n:ℝ)^2 ≤
        ((run M.step O start k).2.1:ℝ) / (run M.step O start k).2.2 := by
  have h : 192 ≤ n := threshold_large (C := budget (cost ι a b m D)) (circuitBudget_pos _) hn
  let r := n/4-1
  let d := 2*(r+1)
  have hr : r+1 = n/4 := by unfold r; omega
  have hd : 0 < d := by unfold d; omega
  have hn' : n ≤ 4*d := by unfold d; omega
  have I := M.scaled_circuit lib ha hm hD hs hR hd hn' (ℓ := log (R/ε)) rfl (r+1)
  have hℓ : 4 ≤ log (R/ε) := (show (4:ℝ) ≤ n by exact_mod_cast (show 4 ≤ n by omega)).trans hl
  rw [← eps hR he] at hc ht hq ⊢
  obtain ⟨_,z,O,k,w,_,hz,hv,ho,hw,hwork,havg⟩ :=
    I.cubic hA hn hl hr rfl (ScaleBox.correct hR hc)
      (ScaleBox.terminates hR ht) (ScaleBox.cap hR hq)
  have hp := positive_calls (by omega) hℓ (ScaleBox.correct hR hc) ho
  have hh := (le_div_iff₀ (Nat.cast_pos (α:=ℝ) |>.mpr hp)).mpr havg
  refine ⟨R • z,ScaleBox.oracle R O,k,R • w,ScaleBox.box hR hz,ScaleBox.valid hR hv,
    ScaleBox.output hR ho,ScaleBox.dist hR hw,?_⟩
  rw [ScaleBox.ratio hR]
  rw [ScaleBox.run_eq] at hwork hp hh
  exact ⟨hp,hwork,hh⟩

end Feasibility.Survivors.Trial.WordMachine
