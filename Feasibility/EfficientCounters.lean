import Feasibility.EfficientAcceleration

/-!
# Arithmetic evaluation of the public stage counts

A non-strict doubling search followed by one equality test gives
the strict stopping rule even at exact powers of two. The counter
includes the step on equality. The final doubled value can be
reconstructed by a second pass with the same number of additions.
-/

noncomputable section
namespace Feasibility.Efficient.Counter
open Real Reductions Edits.Controller

def strictDouble (x : ℝ) :=
  let k := doubles x
  if (fun z : ℝ => z+z)^[k] 1 = x then k+1 else k

def strictInteger (x : ℝ) :=
  let k := integer x
  if (k:ℝ) = x then k+1 else k

theorem strict_spec (x : ℝ) : x < (2:ℝ)^strictDouble x ∧
    ∀ k < strictDouble x, (2:ℝ)^k ≤ x := by
  obtain ⟨h1,h2⟩ := doubles_spec x
  dsimp only [strictDouble]
  rw [doubling]
  split
  · rename_i he
    refine ⟨?_,fun k hk => ?_⟩
    · rw [pow_succ,he]
      have hp : 0 < x := he ▸ pow_pos (by norm_num) _
      linarith
    · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ hk)).trans_eq he
  · rename_i he
    exact ⟨lt_of_le_of_ne h1 (Ne.symm he),fun k hk => (h2 k hk).le⟩

theorem exact_integer {x : ℝ} (hx : 0 ≤ x) :
    strictInteger x = Iteration.budget x := by
  have hi : x ≤ (integer x:ℝ) := by rw [integer_eq]; exact Nat.le_ceil _
  have h1 := Iteration.budget_gt x
  have h2 := Iteration.budget_le hx
  dsimp only [strictInteger]
  split
  · rename_i he
    refine le_antisymm (Nat.succ_le_of_lt (Nat.cast_lt (α:=ℝ) |>.mp (by rwa [he]))) ?_
    exact (Nat.cast_le (α:=ℝ)).mp (by rw [Nat.cast_add,Nat.cast_one,he]; exact h2)
  · rename_i he
    have ht : x < (integer x : ℝ) := lt_of_le_of_ne hi (Ne.symm he)
    refine le_antisymm ?_ ?_
    · rw [integer_eq]
      exact Nat.ceil_le.mpr h1.le
    · rw [Iteration.budget, Nat.succ_le_iff]
      exact (Nat.floor_lt hx).mpr ht

theorem exact_blocks {x : ℝ} (hx : 1 ≤ x) :
    strictDouble x = Iteration.budget (log x/log 2) := by
  have hp : 0 < x := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hh (k : ℕ) : x < (2:ℝ)^k ↔ log x/log 2 < k := by
    rw [← log_lt_log_iff hp (by positivity),log_pow,div_lt_iff₀ h2]
  have hv : 0 ≤ log x/log 2 := div_nonneg (log_nonneg hx) h2.le
  obtain ⟨hl,hu⟩ := strict_spec x
  have hle := (hh _).mp hl
  apply le_antisymm
  · exact le_of_not_gt fun h => not_le.mpr ((hh _).mpr (Iteration.budget_gt _)) (hu _ h)
  · rw [Iteration.budget, Nat.succ_le_iff]
    exact (Nat.floor_lt hv).mpr hle

theorem exact_phases {D μ δ : ℝ} (hδ : 0 < δ) (h : δ ≤ μ*D^2) :
    strictDouble (μ*D^2/δ) = Nat.find (Restart.phases_count hδ h) + 1 := by
  let m := Nat.find (Restart.phases_count hδ h)
  obtain ⟨hl,hu⟩ := Nat.find_spec (Restart.phases_count hδ h)
  have hlo : (2:ℝ)^m ≤ μ*D^2/δ := (le_div_iff₀ hδ).mpr hl
  have hup : μ*D^2/δ < (2:ℝ)^(m+1) := (div_lt_iff₀ hδ).mpr hu
  obtain ⟨hs,hs'⟩ := strict_spec (μ*D^2/δ)
  refine le_antisymm (le_of_not_gt fun h => not_le.mpr hup (hs' _ h)) ?_
  exact Nat.succ_le_of_lt (lt_of_not_ge fun h => not_le.mpr hs
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans hlo))

theorem exact_levels {d : Type} [Fintype d] (hd : 0 < Fintype.card d) :
    levels hd = doubles (√(Fintype.card d:ℝ)) := by
  have h1 := levels_spec hd
  obtain ⟨h2,h3⟩ := doubles_spec (√(Fintype.card d:ℝ))
  apply le_antisymm
  · by_contra! h
    have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hle
    linarith only [h2,hle,h1.2]
  · exact le_of_not_gt fun h => not_le.mpr (h3 _ h) h1.1

end Feasibility.Efficient.Counter
