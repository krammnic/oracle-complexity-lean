import Feasibility.GateCircuit
import Feasibility.GridEnergy

/-!
# Degree certificates for gate equations and stationarity systems

This file converts formal multivariate polynomials into the certificates
used by the finite grid argument. Reusing an output variable in later
gates does not expand the earlier polynomial into the later equation.
-/
noncomputable section
namespace Feasibility
namespace Grid
variable {I J : Type} {D : ℕ}

theorem Poly.var_pow (i : I) (k : ℕ) : Poly k (fun x => (x i)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using Poly.const (I := I) 1
  | succ k ih => simpa only [pow_succ] using ih.mul (Poly.var i)

theorem Poly.monomial (s : Finset I) (e : I → ℕ) :
    Poly (∑ i ∈ s, e i) (fun x => ∏ i ∈ s, (x i)^(e i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.const (I := I) 1
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (Poly.var_pow i (e i)).mul ih

theorem Poly.of_mv (p : MvPolynomial I ℝ) (hp : p.totalDegree ≤ D) :
    Poly D (fun x => MvPolynomial.eval x p) := by
  simp only [MvPolynomial.eval_eq]
  apply Poly.sum
  intro e he
  exact ((Poly.monomial e.support e).scale (p.coeff e)).up
    ((MvPolynomial.le_totalDegree he).trans hp)

/-- Wire substitution by arbitrary affine coordinate polynomials. -/
theorem Poly.affine {f : (I → ℝ) → ℝ} (hf : Poly D f) (v : (J → ℝ) → I → ℝ)
    (hv : ∀ i, Poly 1 (fun x => v x i)) : Poly D (fun x => f (v x)) := by
  induction hf with
  | const c => exact Poly.const c
  | var i => exact hv i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | up _ ht h => exact h.up ht

variable [DecidableEq I]

def partialAt (f : (I → ℝ) → ℝ) (i : I) (x : I → ℝ) :=
  deriv (fun t => f (vary x i t)) 0

theorem Poly.partialAt {f : (I → ℝ) → ℝ} (hf : Poly D f) (i : I) :
    Poly D (Grid.partialAt f i) := by
  obtain ⟨g,hg,h⟩ := hf.slope i
  exact (show Grid.partialAt f i = g from funext fun x => (h x).deriv).symm ▸ hg

/-- Each Lagrange stationarity equation has degree at most D+1.
The multiplier inputs and the tilt coefficient can be any affine wires.
The partial is taken before they are substituted. -/
theorem Poly.stationarity [Fintype J] {G : J → (I → ℝ) → ℝ}
    (hG : ∀ j, Poly D (G j)) (mu : J → (I → ℝ) → ℝ) (hmu : ∀ j, Poly 1 (mu j))
    (c : (I → ℝ) → ℝ) (hc : Poly 1 c) (i : I) :
    Poly (D+1) (fun x => c x + ∑ j, Grid.partialAt (G j) i x * mu j x) := by
  refine (hc.up (show 1 ≤ D+1 by omega)).add ?_
  exact Poly.sum _ fun j _ => ((hG j).partialAt i).mul (hmu j)

end Grid
namespace Gate.Circuit

variable {σ ι : Type} {a n m D : ℕ}
  (C : Circuit σ ι n a) (L : ι → Graph (Fin a) m D)

theorem poly (q : Fin n → Code m D) (i : Fin n) :
    Grid.Poly D (fun x => MvPolynomial.eval x (eqn C L q i)) :=
  Grid.Poly.of_mv _ (degree C L q i)

/-- Every lifted gate, with arbitrary affine inputs in the global
coordinates, satisfies the degree bound used by the grid argument. -/
theorem poly_affine {I : Type} (q : Fin n → Code m D) (i : Fin n)
    (v : (I → ℝ) → σ ⊕ Fin n → ℝ)
    (hv : ∀ j, Grid.Poly 1 (fun x => v x j)) :
    Grid.Poly D (fun x => MvPolynomial.eval (v x) (eqn C L q i)) :=
  (poly C L q i).affine v hv

end Gate.Circuit
end Feasibility
