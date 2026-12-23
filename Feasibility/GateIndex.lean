import Feasibility.GateSources
import Feasibility.BlockCircuitCounts
import Feasibility.SurvivorPolynomial

/-!
# Fitting actual circuit indices in the description count

There are two groups of r free and complementary coordinates, a column of
size d, h advice entries and g gate outputs. The input alphabet of an
operand thus has size 2d+h+g when d=2r. This count includes unreachable
indices, so no semialgebraic assumption on the reachable indices is needed.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open BlockWitness BlockWitness.Cube

variable {d r h g a C c q n : ℕ} {ι : Type} {ℓ : ℝ}

theorem index_bound [Fintype ι] [Nonempty ι] (hd : d=2*r) (hr : 0<r)
    (ha : a≤C) (hi : Fintype.card ι ≤ C) (hw : 2*d+h+g ≤ C*d^2) :
    0 < Fintype.card (Index d r h g a ι) ∧
      Fintype.card (Index d r h g a ι) ≤ Fintype.card (Cube.Description d C) := by
  rw [index_card,description_card]
  have hι : 0 < Fintype.card ι := Fintype.card_pos
  have hC := hι.trans_le hi
  have hd' : 0 < d := by omega
  have hsize : r+(d+(h+r))+g ≤ C*d^2 := by omega
  have hbase : Fintype.card ι * (r+(d+(h+r))+g)^a ≤ C * (C*d^2)^C :=
    Nat.mul_le_mul hi ((Nat.pow_le_pow_left hsize _).trans
      (Nat.pow_le_pow_right (by positivity) ha))
  exact ⟨by positivity,Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (by positivity) (by omega)))⟩

theorem source_budget (hd : 0 < d) (hq : q ≤ d)
    (hh : h ≤ c*d*(q+1)) (hg : g ≤ c*d*(q+1)) :
    2*d+h+g ≤ (4*c+2)*d^2 ∧ h ≤ (4*c+2)*d*(q+1) ∧ g ≤ (4*c+2)*d*(q+1) := by
  have hb : c*d*(q+1) ≤ (4*c+2)*d*(q+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨?_,hh.trans hb,hg.trans hb⟩
  have ht : c*d*(q+1) ≤ c*d*(2*d) := Nat.mul_le_mul_left _ (by omega)
  have hd' : d ≤ d^2 := by nlinarith
  linarith only [hh,hg,ht,hd']

theorem pattern_bound (d q c : ℕ) (ℓ : ℝ) :
    Fintype.card (Pattern d q c ℓ) ≤ Fintype.card (Pattern d q (4*c+2) ℓ) := by
  rw [pattern_card,pattern_card]
  have hc : c ≤ 4*c+2 := by omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ hc) _)

theorem call_bounds (hn : cutoff (allowance (circuitBudget (4*c+2))) ≤ n)
    (hr : r+1 = n/4) (hd : d=2*(r+1)) (hl : (n:ℝ) ≤ ℓ) :
    1 ≤ calls d ℓ (coefficient (circuitBudget (4*c+2))) ∧
    calls d ℓ (coefficient (circuitBudget (4*c+2))) ≤ d :=
  circuit_calls (allowance_one (circuitBudget_pos _)) hn hl (by omega) (by omega)

end Feasibility.Survivors.Trial
