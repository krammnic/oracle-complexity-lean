import Feasibility.BlockCubeBasic
import Feasibility.GateMachineOps
import Feasibility.GateSigns

/-!
# A uniform extension by the three operations used in the compiler

Each operation uses just two sign tests of degree at most two. One test
pins its output, and the other is either the constant positive test or
the strict comparison enabling a partial operation. The original graph
library is carried along unchanged.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Gate BlockWitness FixedReplay Polynomial
variable {a m D n q u L : ℕ} {ι S : Type}

namespace Basic

theorem assign_degree (P : MvPolynomial (Fin a) ℝ) (hp : P.totalDegree ≤ D)
    (hD : 2 ≤ D) : Degree (X - C P) D := by
  refine ⟨by rw [natDegree_X_sub_C]; omega, ?_⟩
  intro k
  rw [coeff_sub,coeff_X,coeff_C]
  by_cases hk : k = 0
  · simpa [hk] using hp
  · split <;> simp [hk]

theorem guard_degree (Q : MvPolynomial (Fin a) ℝ) (hq : Q.totalDegree ≤ D) :
    Degree (C Q) D := by
  refine ⟨by simp,?_⟩
  intro k
  rw [coeff_C]
  by_cases hk : k = 0
  · simpa [hk] using hq
  · simp [hk]

def graphTests (P Q : MvPolynomial (Fin a) ℝ) (i : Fin m) : Test (Fin a) :=
  if i.val = 0 then X - C P else C Q

def accepts (hm : 2 ≤ m) (s : Fin m → Fin 3) : Prop :=
  s ⟨0,by omega⟩ = 1 ∧ s ⟨1,by omega⟩ = 2

theorem test_iff (hm : 2 ≤ m) (P Q : MvPolynomial (Fin a) ℝ)
    (x : Fin a → ℝ) (z : ℝ) :
    accepts hm (fun i => sign ((atInput (graphTests P Q i) x).eval z)) ↔
      z = MvPolynomial.eval x P ∧ 0 < MvPolynomial.eval x Q := by
  simp only [accepts,graphTests,atInput,if_true,one_ne_zero,if_false,map_sub,map_X,
    map_C,eval_sub,eval_X,eval_C,sign_iff]
  simp [strictTest,zeroTest,sub_eq_zero,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]

def assign (hm : 2 ≤ m) (hD : 2 ≤ D) (P Q : MvPolynomial (Fin a) ℝ)
    (hp : P.totalDegree ≤ D) (hq : Q.totalDegree ≤ D) : Graph (Fin a) m D where
  tests := graphTests P Q
  bounded i := by
    unfold graphTests
    split
    · exact assign_degree P hp hD
    · exact guard_degree Q hq
  accepts := accepts hm
  unique x z y hz hy :=
    ((test_iff hm P Q x y).mp hy).1.trans ((test_iff hm P Q x z).mp hz).1.symm

def first (ha : 3 ≤ a) : Fin a := ⟨0,by omega⟩
def second (ha : 3 ≤ a) : Fin a := ⟨1,by omega⟩
def third (ha : 3 ≤ a) : Fin a := ⟨2,by omega⟩

def multiply (ha : 3 ≤ a) : MvPolynomial (Fin a) ℝ :=
  MvPolynomial.X (first ha) * MvPolynomial.X (second ha) + MvPolynomial.X (third ha)

def difference (ha : 3 ≤ a) : MvPolynomial (Fin a) ℝ :=
  MvPolynomial.X (first ha) - MvPolynomial.X (second ha)

theorem multiply_degree (ha : 3 ≤ a) : (multiply ha).totalDegree ≤ 2 := by
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · simp

theorem difference_degree (ha : 3 ≤ a) : (difference ha).totalDegree ≤ 2 := by
  exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

variable (lib : ι → Graph (Fin a) m D) (ha : 3 ≤ a) (hm : 2 ≤ m) (hD : 2 ≤ D)

def extend : ι ⊕ Fin 3 → Graph (Fin a) m D :=
  Sum.elim lib fun j =>
    if j = 0 then assign hm hD 0 1 (by simp) (by simp)
    else if j = 1 then assign hm hD (multiply ha) 1 ((multiply_degree ha).trans hD) (by simp)
    else assign hm hD 0 (difference ha) (by simp) ((difference_degree ha).trans hD)

@[simp] theorem extend_inl (i : ι) : extend lib ha hm hD (.inl i) = lib i := rfl

def extension : Basic (extend lib ha hm hD) where
  zero := .inr 0
  mulAdd := .inr 1
  gt := .inr 2
  i₀ := first ha
  i₁ := second ha
  i₂ := third ha
  h₀₁ := by simp [first,second]
  h₀₂ := by simp [first,third]
  h₁₂ := by simp [second,third]
  validZero x z := by
    exact (test_iff hm (0 : MvPolynomial (Fin a) ℝ) 1 x z).trans (by simp)
  validMulAdd x z := by
    exact (test_iff hm (multiply ha) 1 x z).trans (by simp [multiply])
  validGt x z := by
    exact (test_iff hm 0 (difference ha) x z).trans (by simp [difference,sub_pos])

end Basic

namespace WordMachine
variable {b : ℕ} {K A : Type} (M : WordMachine n a b K A ι)

/-- Only the tags in scalar instructions change. All operations on
machine words, including the tests for branching, remain identical. -/
def lift : WordMachine n a b K A (ι ⊕ Fin 3) where
  code k := match M.code k with
    | .scalar o => .scalar ⟨o.src,o.eval,Sum.inl ∘ o.tag,o.next,o.route⟩
    | .ask o => .ask o
    | .output src => .output src
    | .negative => .negative
    | .invalid => .invalid

theorem lift_step : M.lift.step = M.step := by
  funext s
  simp only [step,lift]
  cases M.code s.1 <;> rfl

theorem lift_lib (lib : ι → Graph (Fin a) m D) (ha : 3 ≤ a) (hm : 2 ≤ m) (hD : 2 ≤ D)
    (hs : ∀ k o, M.code k = .scalar o → ∀ x j y,
      (lib (o.tag j)).Valid x y ↔ o.eval x = (j,y)) :
    M.lift.Library (Basic.extend lib ha hm hD) := by
  let B := Basic.extension lib ha hm hD
  refine ⟨⟨B.zero,fun x => (B.validZero x 0).mpr rfl⟩,?_⟩
  intro k o ho
  simp only [lift] at ho
  cases hk : M.code k with
  | scalar s =>
    rw [hk] at ho
    cases ho
    exact hs k s hk
  | _ => rw [hk] at ho; contradiction

end WordMachine
end Feasibility.Survivors.Trial
