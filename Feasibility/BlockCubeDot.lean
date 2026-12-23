import Feasibility.BlockCubeBasic

/-! # A triangular arithmetic circuit for a parallel family of dot products -/
noncomputable section
namespace Feasibility.Survivors.Trial.Arithmetic
open FixedReplay BlockWitness Gate

variable {ι X : Type} {a m D q n : ℕ} {lib : ι → Graph (Fin a) m D}

def accum (u : Fin q → X) (j : Fin q) (t : ℕ) (ht : t ≤ n) : X ⊕ Fin (n*q) :=
  match t with
  | 0 => Sum.inl (u j)
  | s+1 => Sum.inr (finProdFinEquiv (⟨s,ht⟩,j))

theorem accum_lt (u : Fin q → X) (j : Fin q) (i : Fin n) (k : Fin (n*q))
    (he : accum u j i.val i.isLt.le = .inr k) : k < finProdFinEquiv (i,j) := by
  rcases i with ⟨_|i,hi⟩
  · contradiction
  · obtain rfl := Sum.inr.inj he
    change j.val + q*i < j.val + q*(i+1)
    have := j.isLt
    rw [Nat.mul_succ]
    omega

variable (B : Basic lib) (u : Fin q → X) (v w : Fin q → Fin n → X)

def dot : Circuit X ι (n*q) a := fun k =>
  let (i,j) := finProdFinEquiv.symm k
  (B.mulAdd, B.wire (.inl (v j i)) (.inl (w j i)) (accum u j i.val i.isLt.le))

theorem dot_gate (i : Fin n) (j : Fin q) :
    dot B u v w (finProdFinEquiv (i,j)) =
      (B.mulAdd, B.wire (.inl (v j i)) (.inl (w j i)) (accum u j i.val i.isLt.le)) := by
  simp [dot]

theorem dot_earlier : Circuit.Earlier (dot B u v w) := by
  intro k l s hs
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [dot_gate] at hs
  simp only at hs
  rcases B.cases (.inl (v j i)) (.inl (w j i)) (accum (n:=n) u j i.val i.isLt.le) l with h|h|h
  · rw [h] at hs; contradiction
  · rw [h] at hs; contradiction
  · exact accum_lt u j i s (h.symm.trans hs)

variable (x : X → ℝ)

def total (j : Fin q) (t : ℕ) : ℝ :=
  (∑ i ∈ Finset.range t, if hi : i < n then x (v j ⟨i,hi⟩) * x (w j ⟨i,hi⟩) else 0) + x (u j)

theorem total_step (i : Fin n) (j : Fin q) :
    total u v w x j (i.val+1) = x (v j i) * x (w j i) + total u v w x j i.val := by
  unfold total
  rw [Finset.sum_range_succ,dif_pos i.isLt]
  ring

theorem total_done (j : Fin q) :
    total u v w x j n = (∑ i : Fin n, x (v j i) * x (w j i)) + x (u j) := by
  rw [Finset.sum_fin_eq_sum_range,total]

def sums (k : Fin (n*q)) : ℝ :=
  let (i,j) := (finProdFinEquiv (m := n) (n := q)).symm k
  total u v w x j (i.val+1)

theorem sums_gate (i : Fin n) (j : Fin q) :
    sums u v w x (finProdFinEquiv (i,j)) = total u v w x j (i.val+1) := by simp [sums]

theorem dot_run_iff (y : Fin (n*q) → ℝ) :
    Circuit.Run (dot B u v w) lib x y ↔
    ∀ (i : Fin n) (j : Fin q),
      y (finProdFinEquiv (i,j)) = x (v j i) * x (w j i) +
        Sum.elim x y (accum u j i.val i.isLt.le) := by
  unfold Circuit.Run
  rw [← finProdFinEquiv.forall_congr_right]
  simp only [Prod.forall,Circuit.args,dot_gate,B.mul_iff,Sum.elim_inl]

theorem accum_value (j : Fin q) (t : ℕ) (ht : t ≤ n) :
    Sum.elim x (sums u v w x) (accum u j t ht) = total u v w x j t := by
  cases t with
  | zero => simp [accum,total]
  | succ t => exact sums_gate u v w x ⟨t,ht⟩ j

theorem dot_run : Circuit.Run (dot B u v w) lib x (sums u v w x) := by
  rw [dot_run_iff]
  intro i j
  rw [sums_gate,total_step,accum_value]

theorem dot_eval {y : Fin (n*q) → ℝ} (hr : Circuit.Run (dot B u v w) lib x y) (j : Fin q) :
    Sum.elim x y (accum u j n le_rfl) =
      (∑ i : Fin n, x (v j i) * x (w j i)) + x (u j) := by
  have hh (t : ℕ) (ht : t ≤ n) : Sum.elim x y (accum u j t ht) = total u v w x j t := by
    induction t with
    | zero => simp [accum,total]
    | succ t ih =>
      let i : Fin n := ⟨t,ht⟩
      change y (finProdFinEquiv (i,j)) = total u v w x j (i.val+1)
      rw [(dot_run_iff B u v w x y).mp hr,total_step,ih i.isLt.le]
  exact (hh n le_rfl).trans (total_done _ _ _ _ _)

end Feasibility.Survivors.Trial.Arithmetic
