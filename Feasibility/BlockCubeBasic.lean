import Feasibility.BlockCubeAdvice
import Feasibility.GateChain

/-! # Designated operations and pins for the reply circuits -/
noncomputable section
namespace Feasibility.Survivors.Trial
open FixedReplay BlockWitness Gate

variable {ι : Type} {a m D d q n : ℕ} {lib : ι → Graph (Fin a) m D}

structure Basic (lib : ι → Graph (Fin a) m D) where
  zero : ι
  mulAdd : ι
  gt : ι
  i₀ : Fin a
  i₁ : Fin a
  i₂ : Fin a
  h₀₁ : i₀ ≠ i₁
  h₀₂ : i₀ ≠ i₂
  h₁₂ : i₁ ≠ i₂
  validZero : ∀ x z, (lib zero).Valid x z ↔ z = 0
  validMulAdd : ∀ x z, (lib mulAdd).Valid x z ↔ z = x i₀ * x i₁ + x i₂
  validGt : ∀ x z, (lib gt).Valid x z ↔ z = 0 ∧ x i₁ < x i₀

namespace Basic
variable (B : Basic lib) {X : Type}

def wire (x y z : X) (l : Fin a) : X := if l = B.i₀ then x else if l = B.i₁ then y else z

theorem cases (x y z : X) (l : Fin a) :
    B.wire x y z l = x ∨ B.wire x y z l = y ∨ B.wire x y z l = z := by
  unfold wire
  split_ifs <;> simp

theorem mul_iff (x y z : X) (f : X → ℝ) (v : ℝ) :
    (lib B.mulAdd).Valid (f ∘ B.wire x y z) v ↔ v = f x * f y + f z := by
  simp [B.validMulAdd,wire,B.h₀₁.symm,B.h₀₂.symm,B.h₁₂.symm]

theorem gt_iff (x y z : X) (f : X → ℝ) (v : ℝ) :
    (lib B.gt).Valid (f ∘ B.wire x y z) v ↔ v = 0 ∧ f y < f x := by
  simp [B.validGt,wire,B.h₀₁.symm]

end Basic
namespace Arithmetic

abbrev Before (d n q : ℕ) := Fin 2 ⊕ (Fin d ⊕ Fin d) ⊕ (Fin q × Option (Fin n))
abbrev After (n q : ℕ) := Unit ⊕ (Fin q × Option (Fin n)) ⊕ (Fin q × Fin n)

def value (c : Cut (Vec n)) : Option (Fin n) → ℝ
  | none => c.b
  | some i => c.a i

def before (p : Fin q → Coeff n) (z b : Vec d) : Before d n q → ℝ
  | .inl i => if i = 0 then 0 else -1
  | .inr (.inl (.inl i)) => z i
  | .inr (.inl (.inr i)) => b i
  | .inr (.inr (i,none)) => (p i).2
  | .inr (.inr (i,some j)) => (p i).1 j

def after (C : Fin q → Cut (Vec n)) (W : Fin q → Vec n) : After n q → ℝ
  | .inl _ => 0
  | .inr (.inl (i,j)) => value (C i) j
  | .inr (.inr (i,j)) => W i j

theorem value_ext {c c' : Cut (Vec n)} (h : ∀ i, value c i = value c' i) : c = c' := by
  cases c
  cases c'
  exact congr (congrArg Cut.mk (PiLp.ext fun i => h (.some i))) (h none)

end Arithmetic
end Feasibility.Survivors.Trial
