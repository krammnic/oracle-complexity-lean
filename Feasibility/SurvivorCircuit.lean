import Feasibility.GateCompile

/-!
# High precision for deterministic algorithms with bounded trial circuits

The library, arity, number of tests, degrees, and resource constant c
are fixed before the dimension and precision. The hypothesis about the
algorithm is equality of its stopped trial relation with the language of
finite circuits. No geometric, genericity or covering premise occurs.
-/
noncomputable section
namespace Feasibility.Survivors
open FixedReplay BlockWitness BlockWitness.Cube Gate Real
variable {n r d h g a m D L c : ℕ} {ℓ A : ℝ} {S ι : Type} [Fintype ι] [Nonempty ι]
  {step : S → Action (Vec n) S} {start : S} {lib : ι → Graph (Fin a) m D}

def budget (c : ℕ) := circuitBudget (4*c+2)
def alpha (c : ℕ) := coefficient (budget c)
def blockCalls (c d : ℕ) (ℓ : ℝ) := calls d ℓ (alpha c)

theorem alpha_pos (c : ℕ) : 0 < alpha c := coefficient_pos (circuitBudget_pos _)

/-- Resource bounds and semantic equivalence to a union of circuits.
The library operations are partial, single-valued, bounded-arity graphs.
The number L counts paths before the auxiliary signs are chosen. -/
structure CircuitRuns (step : S → Action (Vec n) S) (lib : ι → Graph (Fin a) m D)
    (c d r h g L : ℕ) (ℓ : ℝ) : Prop where
  ops : Fintype.card ι ≤ c
  arity : a ≤ c
  tests : 0 < m ∧ m ≤ c
  degree : 0 < D ∧ D ≤ c
  shared : h ≤ c*d*(blockCalls c d ℓ+1)
  gates : g ≤ c*d*(blockCalls c d ℓ+1)
  paths : 0 < L ∧ L ≤ Fintype.card (Pattern d (blockCalls c d ℓ) c ℓ)
  simulation : Trial.Simulates step lib d r h g L (blockCalls c d ℓ) ℓ

namespace CircuitRuns
variable (M : CircuitRuns step lib c d (r+1) h g L ℓ)

include M in
theorem reduction (hn : cutoff (allowance (budget c)) ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hr : r+1 = n/4) (hd : d=2*(r+1)) :
    Bounds (Trial.family hd h g lib) (budget c) (L*Fintype.card (Trial.CodeList g m D))
      (blockCalls c d ℓ) ℓ ∧
    Paths (Trial.family hd h g lib) (L*Fintype.card (Trial.CodeList g m D)) ℓ
      (RequestGood step (r+1) d (budget c) ℓ) := by
  have hd' : 0 < d := by omega
  obtain ⟨hq,hq'⟩ := Trial.call_bounds (c := c) hn hr hd hl
  obtain ⟨hw,hh,hg⟩ := Trial.source_budget hd' hq' M.shared M.gates
  have hB := Trial.index_bound hd (Nat.succ_pos r)
    (M.arity.trans (by omega : c ≤ 4*c+2)) (M.ops.trans (by omega : c ≤ 4*c+2)) hw
  have hn' : 192 ≤ n :=
    threshold_large (C := budget c) (A := 0) (circuitBudget_pos _) (max_le hn (by simp))
  refine ⟨?_, Trial.paths _ hn' hl hr hd (Trial.compile hd lib M.simulation)⟩
  exact circuitBounds (M := 0) _ hd rfl rfl hd' hq' hq (by omega : 0 < 4*c+2)
    (M.tests.2.trans (by omega)) (M.degree.2.trans (by omega)) hh (Nat.zero_le _) hg
    ⟨M.paths.1,M.paths.2.trans (Trial.pattern_bound _ _ _ _)⟩ hB M.degree.1 M.tests.1

include M in
theorem joint (hn : cutoff (allowance (budget c)) ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hr : r+1 = n/4) (hd : d=2*(r+1))
    (hs : Correct step start (Allowed n ℓ) (exp (-ℓ)))
    (ht : Terminates step start (Allowed n ℓ) (exp (-ℓ))) :
    ∃ (u : MatrixDraw d) (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      z ∈ padded n (matrix u) '' cube d ∧ Allowed n ℓ z ∧ Valid O z (exp (-ℓ)) ∧
      step (run step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-ℓ) ∧
      alpha c/32768 * (n:ℝ)^3 * log (n / exp (-ℓ)) ≤
        ((run step O start k).2.1:ℝ) + (n:ℝ)*(run step O start k).2.2 := by
  obtain ⟨hb,hp⟩ := M.reduction hn hl hr hd
  exact polynomial_joint _ (circuitBudget_pos _) hn hl hr hd hb hp hs ht

include M in
theorem cubic (ha : 0 < A) (hn : threshold (budget c) A ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hr : r+1 = n/4) (hd : d=2*(r+1))
    (hs : Correct step start (Allowed n ℓ) (exp (-ℓ)))
    (ht : Terminates step start (Allowed n ℓ) (exp (-ℓ))) (hq : Cap step start A ℓ) :
    ∃ (u : MatrixDraw d) (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      z ∈ padded n (matrix u) '' cube d ∧ Allowed n ℓ z ∧ Valid O z (exp (-ℓ)) ∧
      step (run step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-ℓ) ∧
      alpha c/65536 * (n:ℝ)^3 * log (n / exp (-ℓ)) ≤ ((run step O start k).2.1:ℝ) ∧
      alpha c/(65536*A) * (n:ℝ)^2 * (run step O start k).2.2 ≤
        ((run step O start k).2.1:ℝ) := by
  obtain ⟨hb,hp⟩ := M.reduction (max_le_iff.mp hn).1 hl hr hd
  exact polynomial_cubic _ (circuitBudget_pos _) ha hn hl hr hd hb hp hs ht hq

end CircuitRuns
end Feasibility.Survivors
