import Feasibility.GateChain
import Feasibility.GateMachine

/-!
# Routing real constants and the two trial blocks

A literal in an operand costs one advice slot. Duplicating literals this
way gives at most arity times gate count slots and needs no memory bound
on the original scalar program. The coordinate shuffle costs no slots.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open BlockWitness Gate Gate.Circuit
namespace Raw
variable {d r a g m D : ℕ} {ι : Type}

abbrev Atom (d : ℕ) := ℝ ⊕ Fin d ⊕ Fin d

def read (A b : Vec d) : Atom d → ℝ := Sum.elim id (Sum.elim (fun i => A i) (fun i => b i))

def literal : Atom d ⊕ Fin g → ℝ := Sum.elim (Sum.elim id (fun _ => 0)) (fun _ => 0)
def constants (C : Circuit (Atom d) ι g a) : Vec (g*a) :=
  vec (fun k => let j := (finProdFinEquiv (m := g) (n := a)).symm k
                literal ((C j.1).2 j.2))

def slot (θ : Order d r) (i : Fin g) (j : Fin a) : Atom d → Pin d r (g*a) :=
  Sum.elim (fun _ => .inr (.inr (.inl (finProdFinEquiv (i,j)))))
    (Sum.elim (fun k => Sum.elim Sum.inl (fun l => .inr (.inr (.inr l))) (θ.symm k))
      (fun k => .inr (.inl k)))

theorem slot_literal (C : Circuit (Atom d) ι g a) (i : Fin g) (j : Fin a) :
    constants C (finProdFinEquiv (i,j)) = literal ((C i).2 j) := by
  change literal ((C (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1).2
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2) = _
  rw [Equiv.symm_apply_apply]

theorem read_slot (θ : Order d r) (C : Circuit (Atom d) ι g a) (b : Vec d) (v z : Vec r)
    (i : Fin g) (j : Fin a) (w : Atom d) (hw : (C i).2 j = .inl w) :
    (pins (b,constants C,v)).read z (slot θ i j w) = read (join θ v z) b w := by
  rcases w with c|k|k
  · simp [pins,Sources.read,slot,read,slot_literal,hw,literal]
  · obtain ⟨l,rfl⟩ := θ.surjective k
    cases l <;> simp [pins,Sources.read,slot,read,join_left,join_right]
  · simp [pins,Sources.read,slot,read]

theorem routed (θ : Order d r) (C : Circuit (Atom d) ι g a)
    (lib : ι → Graph (Fin a) m D) (b : Vec d) (v z : Vec r) (y : Fin g → ℝ) :
    Run (route C (slot θ)) lib ((pins (b,constants C,v)).read z) y ↔
      Run C lib (read (join θ v z) b) y :=
  route_run C (slot θ) lib _ _ _ (read_slot θ C b v z)

def lifted (θ : Order d r) (b : Vec d) (v : Vec r) (x : Vec (r+g)) :=
  value (read (join θ v (input (layout r g) x)) b) (layout r g x).2

theorem lifted_analytic (θ : Order d r) (b : Vec d) (v : Vec r) (j : Atom d ⊕ Fin g)
    (x : Vec (r+g)) : AnalyticAt ℝ (fun t => lifted θ b v t j) x := by
  rcases j with (u|i|i)|k
  · exact analyticAt_const
  · obtain ⟨l,rfl⟩ := θ.surjective i
    cases l with
    | inl i =>
      simp only [lifted,value,Sum.elim_inl,Sum.elim_inr,read,join_left]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) i).analyticAt _).comp
        (input_analytic (layout r g) x)
    | inr i =>
      simp only [lifted,value,Sum.elim_inl,Sum.elim_inr,read,join_right]
      exact analyticAt_const
  · exact analyticAt_const
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g => ℝ) k).analyticAt _).comp
      (analyticAt_snd.comp ((layout r g).analyticAt x))

def point {q n : ℕ} (θ : Order d r) (Q : Fin q → Fin n → Atom d ⊕ Fin g)
    (b : Vec d) (v : Vec r) (i : Fin q) (x : Vec (r+g)) :=
  vec (fun j => lifted θ b v x (Q i j))

theorem point_analytic {q n : ℕ} (θ : Order d r) (Q : Fin q → Fin n → Atom d ⊕ Fin g)
    (b : Vec d) (v : Vec r) (i : Fin q) (x : Vec (r+g)) :
    AnalyticAt ℝ (point θ Q b v i) x :=
  ((coords n).symm.analyticAt _).comp
    (AnalyticAt.pi (f := fun j t => lifted θ b v t (Q i j))
      (fun j => lifted_analytic θ b v (Q i j) x))

theorem point_eq {q n : ℕ} (θ : Order d r) (Q : Fin q → Fin n → Atom d ⊕ Fin g)
    (b : Vec d) (v z : Vec r) (y : Fin g → ℝ) (i : Fin q) :
    point θ Q b v i ((layout r g).symm (z,y)) =
      vec (value (read (join θ v z) b) y ∘ Q i) := by
  simp only [point,lifted,input,ContinuousLinearEquiv.apply_symm_apply,Function.comp_def]

end Raw
end Feasibility.Survivors.Trial
