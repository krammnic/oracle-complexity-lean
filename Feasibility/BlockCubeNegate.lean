import Feasibility.BlockCubeDot

/-! # The first n arithmetic operations construct the shared main normal -/
noncomputable section
namespace Feasibility.Survivors.Trial.Arithmetic
open FixedReplay BlockWitness Gate

variable {ι : Type} {a m D q n d : ℕ} {lib : ι → Graph (Fin a) m D} (B : Basic lib)

def coord (_h : 2*d ≤ n) (q : ℕ) (i : Fin n) : Before d n q :=
  if hi : i.val < d then .inr (.inl (.inl ⟨i.val,hi⟩)) else
  if hj : i.val-d < d then .inr (.inl (.inr ⟨i.val-d,hj⟩)) else .inl 0

theorem outside (h : 2*d ≤ n) (a : Pair (Vec d)) (i : Fin n) (hi : 2*d ≤ i.val) :
    inject h a i = 0 := by
  have hl (j : Fin d) : i ≠ lhs h j := by simp only [lhs,ne_eq,Fin.ext_iff]; omega
  have hr (j : Fin d) : i ≠ rhs h j := by simp only [rhs,ne_eq,Fin.ext_iff]; omega
  rw [← single (inject h a) i,inject,inner_add_right,inner_sum,inner_sum]
  simp [single,EuclideanSpace.single_apply,hl,hr]

theorem coord_eq (h : 2*d ≤ n) (p : Fin q → Coeff n) (z b : Vec d) (i : Fin n) :
    -(before p z b (coord h q i)) = normalMap h (z,b) i := by
  let u := -FixedReplay.pair z b
  change _ = inject h u i
  have e := project_inject h u
  unfold coord
  split
  next hi =>
    exact (congrArg (fun a : Pair (Vec d) => a.1 ⟨i.val,hi⟩) e).symm
  next hi =>
    split
    next hj =>
      have hh := congrArg (fun a : Pair (Vec d) => a.2 ⟨i.val-d,hj⟩) e
      change inject h u (rhs h ⟨i.val-d,hj⟩) = -b ⟨i.val-d,hj⟩ at hh
      rw [show rhs h ⟨i.val-d,hj⟩ = i by apply Fin.ext; simp only [rhs]; omega] at hh
      exact hh.symm
    next hj =>
      rw [outside h u i (by omega)]
      simp [before]

def negate (h : 2*d ≤ n) (q : ℕ) : Circuit (Before d n q) ι n a :=
  fun i => (B.mulAdd, B.wire (.inl (.inl 1)) (.inl (coord h q i)) (.inl (.inl 0)))

theorem negate_earlier (h : 2*d ≤ n) (q : ℕ) : Circuit.Earlier (negate B h q) := by
  intro i j k
  simp only [negate,Basic.wire]
  split_ifs <;> simp

theorem negate_iff (h : 2*d ≤ n) (p : Fin q → Coeff n) (z b : Vec d) (y : Fin n → ℝ) :
    Circuit.Run (negate B h q) lib (before p z b) y ↔ ∀ i, y i = normalMap h (z,b) i := by
  unfold Circuit.Run
  apply forall_congr'
  intro i
  simp only [Circuit.args,negate,B.mul_iff,Sum.elim_inl]
  change y i = -1 * before p z b (coord h q i) + 0 ↔ _
  rw [neg_one_mul,add_zero,coord_eq]

end Feasibility.Survivors.Trial.Arithmetic
