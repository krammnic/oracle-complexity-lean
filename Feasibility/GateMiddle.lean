import Feasibility.GateLiteral
import Feasibility.GateImage

/-! # Connecting machine instructions to a computed sequence of replies -/
noncomputable section
namespace Feasibility.Survivors.Trial.Raw
open BlockWitness FixedReplay Gate Gate.Circuit
variable {d n r q a g t m D : ℕ} {ι : Type}

abbrev Wire (n q : ℕ) := Fin q × Option (Fin n)
abbrev Input (n q : ℕ) := ℝ ⊕ Wire n q

def cutRead (C : Fin q → Cut (Vec n)) : Wire n q → ℝ
  | (i,none) => (C i).b
  | (i,some j) => (C i).a j

def decoded (u : Wire n q → ℝ) (i : Fin q) : Cut (Vec n) :=
  ⟨vec (fun j => u (i,some j)),u (i,none)⟩

theorem cut_read (u : Wire n q → ℝ) (j : Wire n q) : cutRead (decoded u) j = u j := by
  rcases j with ⟨i,_|k⟩ <;> rfl

def rearrange : Ref n q t → Input n q ⊕ Fin t :=
  Sum.elim (fun x => .inl (.inl x)) (Sum.elim (fun j => .inl (.inr j)) Sum.inr)

def core (P : Path n q t a ι) : Circuit (Input n q) ι t a :=
  fun i => (P.ops i,rearrange ∘ P.args i)

theorem ordered (P : Path n q t a ι) : Earlier (core P) := by
  intro i j k
  simp only [core, Function.comp_apply]
  rcases he : P.args i j with x|u|l
  · simp [rearrange]
  · simp [rearrange]
  · intro hh
    obtain rfl := Sum.inr.inj hh
    exact P.earlier i j l he

variable (O : Wire n q → Atom d ⊕ Fin g) (P : Path n q t a ι)
  (x : Atom d → ℝ) (y : Fin g → ℝ) (C : Fin q → Cut (Vec n))
  (he : ∀ i, value x y (O i) = cutRead C i) (hx : ∀ c, x (.inl c) = c)

def ports : Input n q → Atom d ⊕ Fin g := Sum.elim (fun c => .inl (.inl c)) O

include he hx in
theorem read_ref (z : Fin t → ℝ) (w : Ref n q t) :
    value (value x y ∘ ports O) z (rearrange w) = Ref.read C z w := by
  rcases w with c|⟨i,_|j⟩|i
  · exact hx c
  · exact he (i,none)
  · exact he (i,some j)
  · rfl

include he hx in
theorem run_core (lib : ι → Graph (Fin a) m D) (z : Fin t → ℝ) :
    Run (core P) lib (value x y ∘ ports O) z ↔ P.Run lib C z := by
  have h (i) : args (core P) (value x y ∘ ports O) z i = Ref.read C z ∘ P.args i := by
    funext j
    exact read_ref O x y C he hx z _
  unfold Run Path.Run
  simp only [h,core]

def query (i : Fin q) (j : Fin n) :=
  next (ports O) t (rearrange (P.points i j))

include he hx in
theorem query_eq (z : Fin t → ℝ) (i : Fin q) :
    vec (value x (Fin.append y z) ∘ query O P i) = P.queries C z i := by
  apply PiLp.ext
  intro j
  change value x (Fin.append y z) (next (ports O) t (rearrange (P.points i j))) =
    Ref.read C z (P.points i j)
  rw [← read_ref O x y C he hx]
  cases rearrange (P.points i j) with
  | inl k => exact extend_value x y z (ports O k)
  | inr k => exact Fin.append_right y z k

def makeImage (θ : Order d r) (F : Circuit (Atom d) ι g a)
    (hf : Earlier F) (Q : Fin q → Fin n → Atom d ⊕ Fin g) :
    Image d r n q (g*a) g a ι where
  board := route F (slot θ)
  θ := constants F
  ordered := route_ordered F (slot θ) hf
  point w := point θ Q (Cube.noisyVector w)
  analytic w := point_analytic θ Q (Cube.noisyVector w)

theorem maps (θ : Order d r) (F : Circuit (Atom d) ι g a)
    (hf : Earlier F) (Q : Fin q → Fin n → Atom d ⊕ Fin g) (lib : ι → Graph (Fin a) m D)
    (w : Cube.NoisyDraw d) (v z : Vec r) (l : ℕ) (W : Fin q → Vec n) :
    (makeImage θ F hf Q).Maps lib w v z l W ↔
      ∃ y, Run F lib (read (join θ v z) (Cube.noisyVector w)) y ∧
        ∀ i : Fin q, i.val < l →
          vec (value (read (join θ v z) (Cube.noisyVector w)) y ∘ Q i) = W i := by
  simp only [Image.Maps,Image.Exec,makeImage,routed,point_eq]

end Feasibility.Survivors.Trial.Raw
