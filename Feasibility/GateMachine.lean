import Feasibility.BlockCubeLabels
import Feasibility.GateProgram

/-!
# Straight-line traces for a machine with scalar memory

A scalar operand can refer to an old word, an entry of a forced reply,
or an earlier gate output. Query points can be routed by reference.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open FixedReplay BlockWitness Gate
variable {n q m a u D L : ℕ} {ι S : Type}

abbrev Ref (n q m : ℕ) := ℝ ⊕ (Fin q × Option (Fin n)) ⊕ Fin m

def Ref.read (C : Fin q → Cut (Vec n)) (y : Fin m → ℝ) : Ref n q m → ℝ
  | .inl v => v
  | .inr (.inl (i,none)) => (C i).b
  | .inr (.inl (i,some k)) => (C i).a k
  | .inr (.inr i) => y i

structure Path (n q m a : ℕ) (ι : Type) where
  ops : Fin m → ι
  args : Fin m → Fin a → Ref n q m
  earlier : ∀ i j k, args i j = .inr (.inr k) → k < i
  length : ℕ
  le : length ≤ q
  points : Fin q → Fin n → Ref n q m
  valid : Prop

def Path.Run (P : Path n q m a ι) (lib : ι → Graph (Fin a) u D)
    (C : Fin q → Cut (Vec n)) (y : Fin m → ℝ) :=
  ∀ i, (lib (P.ops i)).Valid (Ref.read C y ∘ P.args i) (y i)

def Path.queries (P : Path n q m a ι) (C : Fin q → Cut (Vec n))
    (y : Fin m → ℝ) (i : Fin q) : Vec n :=
  vec (Ref.read C y ∘ P.points i)

def RealizesPaths (paths : Fin L → Path n q m a ι) (lib : ι → Graph (Fin a) u D)
    (step : S → Action (Vec n) S) (start : S) :=
  ∀ (C : ℕ → Cut (Vec n)) (W : ℕ → Vec n) (l : ℕ), l ≤ q →
    (Finished step start m q W C l ↔
      ∃ j y, (paths j).valid ∧ (paths j).length = l ∧
        (paths j).Run lib (fun i => C i) y ∧
        ∀ i : Fin q, i.val < l → W i = (paths j).queries (fun i => C i) y i)

end Feasibility.Survivors.Trial
