import Feasibility.GateWires

/-! # Degree bound for all stages of the rational barrier -/
noncomputable section
namespace Feasibility
namespace Grid
theorem Poly.power {I : Type} {k : ℕ} {f : (I → ℝ) → ℝ} (hf : Poly k f) (n : ℕ) :
    Poly (k*n) (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, mul_zero] using Poly.const (I := I) 1
  | succ n ih => simpa only [pow_succ, mul_add, mul_one] using ih.mul hf
end Grid

namespace Gate.Wires
open BlockWitness Grid
variable {I : Type} {p n D : ℕ} (P : Fin n → (Fin p → ℝ) → ℝ)

theorem radial_poly (X : (I → ℝ) → Vec p) (hX : ∀ i, Poly 1 (fun a => X a i)) :
    Poly 2 (fun a => radial (X a)) := by
  simp only [radial, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  refine ((Poly.const 1).up (by decide : 0 ≤ 2)).add ?_
  exact Poly.sum Finset.univ fun i _ => (hX i).power 2

theorem degree (hP : ∀ i, Poly D (P i)) (X : (I → ℝ) → Vec p)
    (Z : (I → ℝ) → Vec (n+1)) (hX : ∀ i, Poly 1 (fun a => X a i))
    (hZ : ∀ i, Poly 1 (fun a => Z a i)) (j : Fin (n+1)) :
    Poly (2*D+3) (fun a => (build P hP).equations (X a,Z a) j) := by
  change Poly _ (fun a => eqs P D (X a) (Z a) j)
  cases j using Fin.cases with
  | zero =>
    simp only [first]
    exact (((hZ 0).mul (radial_poly X hX)).up (by omega)).sub ((Poly.const _).up (by omega))
  | succ i =>
    simp only [step]
    exact (((hZ i.succ).mul ((radial_poly X hX).power D)).up (by omega)).sub
      (((hZ i.castSucc).mul ((hP i).affine (fun a k => X a k) hX)).up (by omega))
end Gate.Wires
end Feasibility
