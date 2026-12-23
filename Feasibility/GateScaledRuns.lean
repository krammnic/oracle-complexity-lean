import Feasibility.GateBound

/-!
# The extra wires for changing the box radius

The compiled circuit multiplies q offsets and qn query coordinates by
fixed scalars. These wires are charged in the polynomial description size,
without changing the machine's scalar or oracle stopping rule.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Gate BlockWitness FixedReplay Raw
variable {d n r q a m D L t : ℕ} {ι S : Type} {ℓ : ℝ}
  {step : S → Action (Vec n) S} {lib : ι → Graph (Fin a) m D}

theorem simulate_bound (B : Basic lib)
    (hp : ∀ s, ∃ P : Fin L → Path n q t a ι, RealizesBound P lib step s (d*q)) :
    Simulates step lib d r (traceSize n q t*a) (traceSize n q t)
      (alternatives d q L ℓ) q ℓ := by
  intro u R ha hd bound
  obtain ⟨A,hA⟩ := enumerate ha.table
  obtain ⟨P,hP⟩ := hp R.state
  choose F hF using fun i J => implements B bound ha hd A J (P i)
  exact ⟨_,assembled_bound P A F lib lib bound ha hd hA hP hF⟩

theorem scaled_size_le (hd : 0 < d) (hn : n ≤ 4*d) (q : ℕ) :
    traceSize n q ((q+d*q)+q*n) ≤ 20*d*(q+1) := by
  unfold traceSize
  have hq := Nat.mul_le_mul_right q hn
  have ht : q ≤ d*q := by simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ d from hd)
  linarith

variable [Fintype ι]
theorem scaled_runs (B : Basic lib) (hd : 0 < d) (hn : n ≤ 4*d)
    (hm : 0 < m) (hD : 0 < D) (b : ℕ) (ℓ : ℝ)
    (hq : q = blockCalls (resource a b m D (Fintype.card ι)) d ℓ)
    (hp : ∀ s, ∃ P : Fin ((b+3)^(d*q+q)) → Path n q ((q+d*q)+q*n) a ι,
      RealizesBound P lib step s (d*q)) :
    CircuitRuns step lib (resource a b m D (Fintype.card ι)) d r
      (traceSize n q ((q+d*q)+q*n)*a) (traceSize n q ((q+d*q)+q*n))
      (alternatives d q ((b+3)^(d*q+q)) ℓ) ℓ := by
  subst q
  have hh := scaled_size_le hd hn (blockCalls (resource a b m D (Fintype.card ι)) d ℓ)
  refine ⟨by unfold resource; omega,by unfold resource; omega,⟨hm,by unfold resource; omega⟩,
    ⟨hD,by unfold resource; omega⟩,?_,?_,labels_le (by unfold resource; omega) _ _ _,
    simulate_bound B hp⟩
  · refine (Nat.mul_le_mul_right a hh).trans ?_
    rw [mul_right_comm, mul_right_comm 20]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold resource; omega))
  · exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold resource; omega)))

end Feasibility.Survivors.Trial
