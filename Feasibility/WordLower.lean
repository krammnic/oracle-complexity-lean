import Feasibility.GateBound
import Feasibility.GateBasic
import Feasibility.GateMachinePaths

/-!
# High-precision lower bounds from the machine instructions alone

A scalar instruction chooses one of b outcomes and writes one real.
Its graph on each outcome is described by the fixed library. The
machine may route words by reference and start with arbitrary advice.
Only semantic correctness and termination are required for the joint
lower bound. The scalar lower bound adds a uniform call budget.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.WordMachine
open Gate BlockWitness FixedReplay Real

variable {n a b m D r d q : ℕ} {K H ι : Type} {ℓ A : ℝ}
  (M : WordMachine n a b K H ι) (lib : ι → Graph (Fin a) m D)

/-- All real-to-discrete conversions have b possible outcomes. A
rejected operation may use a separate outcome with a dummy value. -/
def Recognized :=
  ∀ k o, M.code k = .scalar o → ∀ x j y, (lib (o.tag j)).Valid x y ↔ o.eval x = (j,y)

variable [Fintype ι]

/-- Only the size of the library and the fixed per-step bounds enter. -/
def cost (ι : Type) [Fintype ι] (a b m D : ℕ) :=
  resource a b m D (Fintype.card (ι ⊕ Fin 3))

theorem circuit (ha : 3 ≤ a) (hm : 2 ≤ m) (hD : 2 ≤ D)
    (hs : M.Recognized lib) (hd : 0 < d) (hn : n ≤ 4*d)
    (hq : q = blockCalls (cost ι a b m D) d ℓ) (r : ℕ) :
    CircuitRuns M.step (Basic.extend lib ha hm hD) (cost ι a b m D) d r
      (size n d q*a) (size n d q) (alternatives d q ((b+3)^(d*q+q)) ℓ) ℓ := by
  refine runs (Basic.extension lib ha hm hD) hd hn (by omega) (by omega) b ℓ hq ?_
  intro s
  rw [← M.lift_step]
  exact M.lift.paths _ (M.lift_lib lib ha hm hD hs) s (d*q) q

variable {start : State K H}

/-- Joint charge on one fixed valid ball oracle, without any call cap.
There are no external geometric estimates or compilation premises. -/
theorem joint (ha : 3 ≤ a) (hm : 2 ≤ m) (hD : 2 ≤ D)
    (hs : M.Recognized lib)
    (hn : Cube.cutoff (Cube.allowance (budget (cost ι a b m D))) ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hc : Correct M.step start (Allowed n ℓ) (exp (-ℓ)))
    (ht : Terminates M.step start (Allowed n ℓ) (exp (-ℓ))) :
    ∃ (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      Allowed n ℓ z ∧ Valid O z (exp (-ℓ)) ∧
      M.step (run M.step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-ℓ) ∧
      alpha (cost ι a b m D)/32768 * (n:ℝ)^3 * log (n / exp (-ℓ)) ≤
        ((run M.step O start k).2.1:ℝ) + (n:ℝ)*(run M.step O start k).2.2 := by
  have h : 192 ≤ n :=
    threshold_large (C := budget (cost ι a b m D)) (A := 0)
      (circuitBudget_pos _) (max_le hn (by simp))
  let r := n/4-1
  let d := 2*(r+1)
  have hr : r+1 = n/4 := by unfold r; omega
  have hd : 0 < d := by unfold d; omega
  have hn' : n ≤ 4*d := by unfold d; omega
  have I := M.circuit lib ha hm hD hs hd hn' (ℓ := ℓ) rfl (r+1)
  obtain ⟨_,z,O,k,w,_,hz,rest⟩ := I.joint hn hl hr rfl hc ht
  exact ⟨z,O,k,w,hz,rest⟩

/-- Deterministic scalar work and the corresponding amortized charge
under a call cap. Both inequalities hold in the same terminating run. -/
theorem cubic (ha : 3 ≤ a) (hm : 2 ≤ m) (hD : 2 ≤ D)
    (hs : M.Recognized lib) (hA : 0 < A)
    (hn : threshold (budget (cost ι a b m D)) A ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hc : Correct M.step start (Allowed n ℓ) (exp (-ℓ)))
    (ht : Terminates M.step start (Allowed n ℓ) (exp (-ℓ)))
    (hq : Cap M.step start A ℓ) :
    ∃ (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      Allowed n ℓ z ∧ Valid O z (exp (-ℓ)) ∧
      M.step (run M.step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-ℓ) ∧
      alpha (cost ι a b m D)/65536 * (n:ℝ)^3 * log (n / exp (-ℓ)) ≤
        ((run M.step O start k).2.1:ℝ) ∧
      alpha (cost ι a b m D)/(65536*A) * (n:ℝ)^2 * (run M.step O start k).2.2 ≤
        ((run M.step O start k).2.1:ℝ) := by
  have h : 192 ≤ n :=
    threshold_large (C := budget (cost ι a b m D)) (circuitBudget_pos _) hn
  let r := n/4-1
  let d := 2*(r+1)
  have hr : r+1 = n/4 := by unfold r; omega
  have hd : 0 < d := by unfold d; omega
  have hn' : n ≤ 4*d := by unfold d; omega
  have I := M.circuit lib ha hm hD hs hd hn' (ℓ := ℓ) rfl (r+1)
  obtain ⟨_,z,O,k,w,_,hz,rest⟩ := I.cubic hA hn hl hr rfl hc ht hq
  exact ⟨z,O,k,w,hz,rest⟩

end Feasibility.Survivors.Trial.WordMachine
