import Feasibility.BlockCubeBasic

/-! # Scaling the offsets of q forced cuts -/
noncomputable section
namespace Feasibility.Survivors.Trial.Arithmetic
open Gate

variable {ι : Type} {a m D q : ℕ} {lib : ι → Graph (Fin a) m D} (B : Basic lib)

def scaleInput (R : ℝ) (c : Fin q → ℝ) : Fin 2 ⊕ Fin q → ℝ
  | .inl i => if i = 0 then 0 else R
  | .inr i => c i

def scaler (q : ℕ) : Circuit (Fin 2 ⊕ Fin q) ι q a :=
  fun i => (B.mulAdd,B.wire (.inl (.inl 1)) (.inl (.inr i)) (.inl (.inl 0)))

theorem scaler_earlier (q : ℕ) : Circuit.Earlier (scaler B q) := by
  intro i j k
  simp only [scaler,Basic.wire]
  split_ifs <;> simp

theorem scaler_iff (R : ℝ) (c y : Fin q → ℝ) :
    Circuit.Run (scaler B q) lib (scaleInput R c) y ↔ ∀ i, y i = R * c i := by
  unfold Circuit.Run
  apply forall_congr'
  intro i
  simp only [Circuit.args,scaler,B.mul_iff,Sum.elim_inl]
  change y i = R * c i + 0 ↔ _
  rw [add_zero]

end Feasibility.Survivors.Trial.Arithmetic
