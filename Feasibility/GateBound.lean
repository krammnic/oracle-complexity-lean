import Feasibility.GateEnvelope
import Feasibility.BlockCubePre
import Feasibility.SurvivorCircuit

/-! # Uniform size and label bounds for compiled machine runs -/
noncomputable section
namespace Feasibility.Survivors.Trial
open Gate BlockWitness FixedReplay Raw
variable {d n r q a b m D k L t : ℕ} {ι S : Type} {T : Mat d} {ℓ : ℝ}
  {R : Request d (Vec n) S} {step : S → Action (Vec n) S} {lib : ι → Graph (Fin a) m D}

abbrev size (n d q : ℕ) := traceSize n q (d*q)
abbrev alternatives (d q L : ℕ) (ℓ : ℝ) :=
  Fintype.card (Alternatives d q (Cube.tableSize d q ℓ) L)

theorem implements (B : Basic lib) (bound : 2*d ≤ n) (ha : Admissible R T ℓ r q) (hd : d=2*r)
    (A : Slots (Vec n) k) (J : Fin q → Label d k) (P : Path n q t a ι) :
    ∃ I : Image d r n q (traceSize n q t*a) (traceSize n q t) a ι,
      I.Implements lib P lib bound ha hd A J := by
  let p := coefficients bound T ℓ (centroid R.body) A J
  let j := fun i => mode A (J i)
  exact assemble_path p (Arithmetic.pre B bound j) (Arithmetic.out bound j)
    B bound ha hd A J P (Arithmetic.pre_earlier B bound j) (Arithmetic.pre_iff B bound j p)

theorem simulate (B : Basic lib)
    (hp : ∀ s, ∃ P : Fin L → Path n q (d*q) a ι, RealizesPaths P lib step s) :
    Simulates step lib d r (size n d q*a) (size n d q) (alternatives d q L ℓ) q ℓ := by
  intro u R ha hd bound
  obtain ⟨A,hA⟩ := enumerate ha.table
  obtain ⟨P,hP⟩ := hp R.state
  choose F hF using fun i J => implements B bound ha hd A J (P i)
  exact ⟨_,assembled_realizes P A F lib lib bound ha hd hA hP hF⟩

def resource (a b m D N : ℕ) := N + m + D + 20*(a+1) + 4*(b+3)

theorem size_le (hd : 0 < d) (hn : n ≤ 4*d) (q : ℕ) :
    size n d q ≤ 12*d*(q+1) := by
  unfold size traceSize
  have hq := Nat.mul_le_mul_right q hn
  have ht : q ≤ d*q := by simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ d from hd)
  linarith

theorem labels_le {c : ℕ} (hc : 4*(b+3) ≤ c) (d q : ℕ) (ℓ : ℝ) :
    0 < alternatives d q ((b+3)^(d*q+q)) ℓ ∧
    alternatives d q ((b+3)^(d*q+q)) ℓ ≤ Fintype.card (Cube.Pattern d q c ℓ) := by
  unfold alternatives
  rw [packed_count,Cube.pattern_card,pow_add,mul_assoc,← mul_pow]
  have hb := label_bound (d := d) (q := q) (ℓ := ℓ)
  rw [label_card] at hb
  refine ⟨by positivity,Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left ?_ _)⟩
  exact (Nat.mul_le_mul_left (b+3) hb).trans (by
    rw [← mul_assoc, mul_comm (b+3)]
    exact Nat.mul_le_mul_right _ hc)

variable [Fintype ι]
theorem runs (B : Basic lib) (hd : 0 < d) (hn : n ≤ 4*d)
    (hm : 0 < m) (hD : 0 < D) (b : ℕ) (ℓ : ℝ)
    (hq : q = blockCalls (resource a b m D (Fintype.card ι)) d ℓ)
    (hp : ∀ s, ∃ P : Fin ((b+3)^(d*q+q)) → Path n q (d*q) a ι, RealizesPaths P lib step s) :
    CircuitRuns step lib (resource a b m D (Fintype.card ι)) d r (size n d q*a) (size n d q)
      (alternatives d q ((b+3)^(d*q+q)) ℓ) ℓ := by
  subst q
  have hh := size_le hd hn (blockCalls (resource a b m D (Fintype.card ι)) d ℓ)
  refine ⟨by unfold resource; omega,by unfold resource; omega,⟨hm,by unfold resource; omega⟩,
    ⟨hD,by unfold resource; omega⟩,?_,?_,labels_le (by unfold resource; omega) _ _ _,simulate B hp⟩
  · refine (Nat.mul_le_mul_right a hh).trans ?_
    rw [mul_right_comm, mul_right_comm 12]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold resource; omega))
  · exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold resource; omega)))

end Feasibility.Survivors.Trial
