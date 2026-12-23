import Feasibility.BlockCubeDot

/-! # Arithmetic certification of all rejections used by a trace -/
noncomputable section
namespace Feasibility.Survivors.Trial.Arithmetic
open FixedReplay BlockWitness Gate
open scoped RealInnerProductSpace

variable {ι : Type} {a m D q n : ℕ} {lib : ι → Graph (Fin a) m D} (B : Basic lib)

def start (_i : Fin q) : After n q := .inl ()
def normal (i : Fin q) (j : Fin n) : After n q := .inr (.inl (i,some j))
def query (i : Fin q) (j : Fin n) : After n q := .inr (.inr (i,j))
def offset (i : Fin q) : After n q := .inr (.inl (i,none))

def test (n q l : ℕ) : Circuit (After n q ⊕ Fin (n*q)) ι q a :=
  fun i => (if i.val < l then B.gt else B.zero,
    B.wire (.inl (accum start i n le_rfl)) (.inl (.inl (offset i))) (.inl (.inl (start i))))

theorem test_earlier (n q l : ℕ) : Circuit.Earlier (test B n q l) := by
  intro i j k
  simp only [test,Basic.wire]
  split_ifs <;> simp

def post (n q l : ℕ) : Circuit (After n q) ι (n*q+q) a :=
  Circuit.chain (dot B start normal query) (test B n q l) id

theorem post_earlier (n q l : ℕ) : Circuit.Earlier (post B n q l) :=
  Circuit.chain_ordered _ _ _ (dot_earlier _ _ _ _) (test_earlier B n q l)

variable (l : ℕ) (C : Fin q → Cut (Vec n)) (W : Fin q → Vec n)

theorem post_dot {y : Fin (n*q) → ℝ}
    (hr : Circuit.Run (dot B start normal query) lib (after C W) y) (i : Fin q) :
    Circuit.value (after C W) y (accum start i n le_rfl) = ⟪(C i).a,W i⟫ := by
  rw [Circuit.value,dot_eval _ _ _ _ _ hr,inner_eq]
  simp [start,normal,query,after,value]

theorem test_iff {y : Fin (n*q) → ℝ}
    (hr : Circuit.Run (dot B start normal query) lib (after C W) y)
    (z : Fin q → ℝ) :
    Circuit.Run (test B n q l) lib (Circuit.value (after C W) y ∘ id) z ↔
      ∀ i, z i = 0 ∧ (i.val < l → Reject (C i) (W i)) := by
  unfold Circuit.Run
  apply forall_congr'
  intro i
  by_cases hi : i.val < l
  · simp only [Circuit.args,test,if_true,B.gt_iff,Sum.elim_inl,
      Function.comp_apply,id_eq,post_dot B C W hr,hi,true_implies]
    rfl
  · simp [test,hi,B.validZero]

theorem post_iff :
    (∃ y, Circuit.Run (post B n q l) lib (after C W) y) ↔
      ∀ i : Fin q, i.val < l → Reject (C i) (W i) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨u,z,rfl⟩ := Circuit.split_values y
    rw [post,Circuit.chain_run] at hy
    exact fun i => ((test_iff B l C W hy.1 z).mp hy.2 i).2
  · intro h
    let y := sums start normal query (after C W)
    refine ⟨Fin.append y (fun _ : Fin q => (0:ℝ)),?_⟩
    rw [post,Circuit.chain_run]
    have hr := dot_run B start normal query (after C W)
    exact ⟨hr,(test_iff B l C W hr _).mpr fun i => ⟨rfl,h i⟩⟩

end Feasibility.Survivors.Trial.Arithmetic
