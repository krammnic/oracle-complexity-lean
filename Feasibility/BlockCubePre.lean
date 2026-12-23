import Feasibility.BlockCubeNegate

/-!
# Computing every forced reply before running the machine

The normal block is shared. The nq products compute all potential main
offsets. Each label either uses that result or reads the normal and
offset directly from the stored coefficients.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.Arithmetic
open FixedReplay BlockWitness Gate
open scoped RealInnerProductSpace

variable {ι : Type} {a m D q n d : ℕ} {lib : ι → Graph (Fin a) m D}
  (B : Basic lib) (h : 2*d ≤ n) (J : Fin q → Mode)

def bias (i : Fin q) : Before d n q ⊕ Fin n := .inl (.inr (.inr (i,none)))
def factor (_i : Fin q) (j : Fin n) : Before d n q ⊕ Fin n := .inr j
def centerPin (i : Fin q) (j : Fin n) : Before d n q ⊕ Fin n :=
  .inl (.inr (.inr (i,some j)))

def pre (_J : Fin q → Mode) : Circuit (Before d n q) ι (n+n*q) a :=
  Circuit.chain (negate B h q) (dot B bias factor centerPin) id

def out (_h : 2*d ≤ n) (J : Fin q → Mode) (t : Fin q × Option (Fin n)) :
    Before d n q ⊕ Fin (n+n*q) :=
  match J t.1 with
  | .main => match t.2 with
    | .some i => Circuit.extend (n*q) (.inr i)
    | none => Circuit.next id (n*q) (accum bias t.1 n le_rfl)
  | _ => .inl (.inr (.inr t))

theorem pre_earlier : Circuit.Earlier (pre B h J) :=
  Circuit.chain_ordered _ _ _ (negate_earlier B h q) (dot_earlier _ _ _ _)

theorem next_value {X : Type} (x : X → ℝ) (y : Fin n → ℝ) (z : Fin q → ℝ)
    (j : (X ⊕ Fin n) ⊕ Fin q) :
    Circuit.value x (Fin.append y z) (Circuit.next id q j) =
    Sum.elim (Circuit.value x y ∘ id) z j := by
  cases j with
  | inl _ => exact Circuit.extend_value _ _ _ _
  | inr u => exact Fin.append_right y z u

variable (p : Fin q → Coeff n) (z b : Vec d)

theorem pre_run : ∃ y, Circuit.Run (pre B h J) lib (before p z b) y := by
  let x := before p z b
  let y := fun i => normalMap h (z,b) i
  let v := sums bias factor centerPin (Circuit.value x y ∘ id)
  refine ⟨Fin.append y v,?_⟩
  rw [pre,Circuit.chain_run]
  exact ⟨(negate_iff B h p z b y).mpr (fun _ => rfl),dot_run _ _ _ _ _⟩

theorem pre_eval {y : Fin (n+n*q) → ℝ} (hr : Circuit.Run (pre B h J) lib (before p z b) y)
    (t : Fin q × Option (Fin n)) :
    Sum.elim (before p z b) y (out h J t) =
      value (responseAt h (p t.1) z b (J t.1)) t.2 := by
  obtain ⟨v,u,rfl⟩ := Circuit.split_values y
  rw [pre,Circuit.chain_run] at hr
  have he := (negate_iff B h p z b v).mp hr.1
  rcases t with ⟨i,(_|k)⟩
  · change Circuit.value (before p z b) (Fin.append v u) (out h J (i,none)) =
      value (responseAt h (p i) z b (J i)) none
    cases hj : J i with
    | main =>
      simp only [out,hj,next_value,dot_eval B bias factor centerPin _ hr.2,responseAt,value,
        inner_eq]
      simp [factor,bias,centerPin,Circuit.value,before,he]
    | prior | missing | fixed => simp only [out,hj]; rfl
  · change Circuit.value (before p z b) (Fin.append v u) (out h J (i,some k)) =
      value (responseAt h (p i) z b (J i)) (some k)
    cases hj : J i with
    | main => simp only [out,hj,Circuit.extend_value]; exact he k
    | prior | missing | fixed => simp only [out,hj]; rfl

theorem pre_iff (C : Fin q → Cut (Vec n)) :
    (∃ y, Circuit.Run (pre B h J) lib (before p z b) y ∧
      ∀ t, Sum.elim (before p z b) y (out h J t) = value (C t.1) t.2) ↔
      C = fun i => responseAt h (p i) z b (J i) := by
  constructor
  · rintro ⟨y,hr,he⟩
    funext i
    exact value_ext fun j => (he (i,j)).symm.trans (pre_eval B h J p z b hr (i,j))
  · intro he
    subst C
    obtain ⟨y,hr⟩ := pre_run B h J p z b
    exact ⟨y,hr,pre_eval B h J p z b hr⟩

end Feasibility.Survivors.Trial.Arithmetic
