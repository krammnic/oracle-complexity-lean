import Feasibility.GateMiddle
import Feasibility.BlockCubeScaler
import Feasibility.WordScale
import Feasibility.GateSim

/-!
# The scaled trace as an ordinary gate path

Use one extra gate per offset before running the original program, and
one extra gate per coordinate of every proposed query afterwards.
These gates are part of the *description*, not of the charged run.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.ScaleBox
open Gate Gate.Circuit Raw BlockWitness FixedReplay
variable {n q t m D a L : ℕ} {ι S : Type} {lib : ι → Graph (Fin a) m D}

def pack : Input n q ⊕ Fin t → Ref n q t :=
  Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)

def input (C : Fin q → Cut (Vec n)) : Input n q → ℝ := Sum.elim id (cutRead C)

theorem pack_read (C : Fin q → Cut (Vec n)) (y : Fin t → ℝ) (j : Input n q ⊕ Fin t) :
    Ref.read C y (pack j) = value (input C) y j := by
  rcases j with (x|⟨i,_|j⟩)|i <;> rfl

def path (F : Circuit (Input n q) ι t a) (hf : Earlier F)
    (Q : Fin q → Fin n → Fin t) (l : ℕ) (hl : l ≤ q) (v : Prop) : Path n q t a ι where
  ops i := (F i).1
  args i := pack ∘ (F i).2
  earlier := by
    intro i j k
    rw [Function.comp_apply]
    rcases hh : (F i).2 j with (x|y)|z
    · simp [pack]
    · simp [pack]
    · intro h
      obtain rfl := Sum.inr.inj (Sum.inr.inj h)
      exact hf i j z hh
  points i j := .inr (.inr (Q i j))
  length := l
  le := hl
  valid := v

theorem path_iff (F : Circuit (Input n q) ι t a) (hf : Earlier F)
    (Q : Fin q → Fin n → Fin t) (l : ℕ) (hl : l ≤ q) (v : Prop)
    (C : Fin q → Cut (Vec n)) (y : Fin t → ℝ) :
    (path F hf Q l hl v).Run lib C y ↔ Run F lib (input C) y := by
  have h (i) : Ref.read C y ∘ (path F hf Q l hl v).args i = args F (input C) y i :=
    funext fun j => pack_read _ _ _
  unfold Path.Run Run
  apply forall_congr'
  intro i
  rw [h]
  rfl

variable (B : Basic lib) (R : ℝ) (P : Path n q t a ι)

def source (n q : ℕ) : Fin 2 ⊕ Fin q → Input n q :=
  Sum.elim (fun i => .inl (if i = 0 then 0 else R)) (fun i => .inr (i,none))

def offset (n q : ℕ) := route (Arithmetic.scaler B q) (fun _ _ => source R n q)

def replace : Input n q → Input n q ⊕ Fin q
  | .inl c => .inl (.inl c)
  | .inr (i,none) => .inr i
  | .inr (i,some j) => .inl (.inr (i,some j))

def pair (i : Fin (q*n)) := (finProdFinEquiv (m := q) (n := n)).symm i

def finalPins : Fin 2 ⊕ Fin (q*n) → Input n q ⊕ Fin (q+t) :=
  Sum.elim (fun i => .inl (.inl (if i = 0 then 0 else R⁻¹)))
    (fun i => next replace t (rearrange (P.points (pair i).1 (pair i).2)))

def gates := chain (chain (offset B R n q) (core P) replace)
  (Arithmetic.scaler B (q*n)) (finalPins R P)

theorem gates_order : Earlier (gates B R P) :=
  chain_ordered _ _ _ (chain_ordered _ _ _
    (route_ordered _ _ (Arithmetic.scaler_earlier B q)) (ordered P))
      (Arithmetic.scaler_earlier B _)

def compile : Path n q ((q+t)+q*n) a ι :=
  path (gates B R P) (gates_order B R P)
    (fun i j => Fin.natAdd (q+t) (finProdFinEquiv (i,j))) P.length P.le P.valid

def off (C : Fin q → Cut (Vec n)) (i : Fin q) := R*(C i).b

theorem offset_run (C : Fin q → Cut (Vec n)) (y : Fin q → ℝ) :
    Run (offset B R n q) lib (input C) y ↔ y = off R C := by
  rw [offset,route_run _ _ _ (Arithmetic.scaleInput R (fun i => (C i).b)) _ _
    (by intro i j k _; rcases k with l|l <;> rfl), Arithmetic.scaler_iff,funext_iff]
  rfl

def translate (C : Fin q → Cut (Vec n)) := scaleCut R ∘ C

theorem read_one (C : Fin q → Cut (Vec n)) (z : Fin t → ℝ) (j : Ref n q t) :
    value (value (input C) (off R C) ∘ replace) z (rearrange j) =
      Ref.read (translate R C) z j := by
  rcases j with x|⟨i,_|j⟩|i <;> rfl

theorem core_run (C : Fin q → Cut (Vec n)) (z : Fin t → ℝ) :
    Run (core P) lib (value (input C) (off R C) ∘ replace) z ↔ P.Run lib (translate R C) z := by
  have he (i) : args (core P) (value (input C) (off R C) ∘ replace) z i =
      Ref.read (translate R C) z ∘ P.args i := funext fun _ => read_one R _ _ _
  unfold Run Path.Run
  simp only [he,core]

def coord (C : Fin q → Cut (Vec n)) (z : Fin t → ℝ) (i : Fin (q*n)) :=
  P.queries (translate R C) z (pair i).1 (pair i).2

theorem last_input (C : Fin q → Cut (Vec n)) (z : Fin t → ℝ) :
    value (input C) (Fin.append (off R C) z) ∘ finalPins R P =
      Arithmetic.scaleInput R⁻¹ (coord R P C z) := by
  funext j
  cases j with
  | inl => rfl
  | inr i =>
    let w := P.points (pair i).1 (pair i).2
    change value (input C) (Fin.append (off R C) z) (next replace t (rearrange w)) =
      Ref.read (translate R C) z w
    rw [← read_one]
    cases rearrange w with
    | inl k => exact extend_value _ _ _ (replace k)
    | inr k => exact Fin.append_right _ _ k

theorem compiled_run (C : Fin q → Cut (Vec n)) (y : Fin q → ℝ) (z : Fin t → ℝ)
    (w : Fin (q*n) → ℝ) :
    (compile B R P).Run lib C (Fin.append (Fin.append y z) w) ↔
      y = off R C ∧ P.Run lib (translate R C) z ∧
      ∀ i, w i = R⁻¹ * coord R P C z i := by
  rw [compile,path_iff,gates,chain_run,chain_run,offset_run,and_assoc]
  apply and_congr_right
  intro he
  subst y
  rw [core_run,last_input,Arithmetic.scaler_iff]

theorem compiled_points (C : Fin q → Cut (Vec n)) (y : Fin q → ℝ) (z : Fin t → ℝ)
    (w : Fin (q*n) → ℝ) (hw : ∀ i, w i = R⁻¹ * coord R P C z i) (i : Fin q) :
    (compile B R P).queries C (Fin.append (Fin.append y z) w) i =
      R⁻¹ • P.queries (translate R C) z i := by
  apply PiLp.ext
  intro j
  change Fin.append (Fin.append y z) w (Fin.natAdd (q+t) (finProdFinEquiv (i,j))) = _
  rw [Fin.append_right, hw, coord, pair, Equiv.symm_apply_apply]
  rfl

theorem realize {f : S → Action (Vec n) S} {s : S} {ps : Fin L → Path n q t a ι}
    (hR : 0 < R) (hp : RealizesPaths ps lib f s) :
    RealizesBound (fun j => compile B R (ps j)) lib (step R f) s t := by
  intro C W l hl
  rw [finished_iff hR,hp _ _ l hl]
  let c : Fin q → Cut (Vec n) := fun i => C i
  constructor
  · rintro ⟨j,z,hv,he,hz,hW⟩
    let w := fun i => R⁻¹ * coord R (ps j) c z i
    let y := off R c
    refine ⟨j, Fin.append (Fin.append y z) w,hv,he,
      (compiled_run B R _ c _ _ _).mpr ⟨rfl,hz,fun _ => rfl⟩,?_⟩
    intro i hi
    rw [compiled_points B R (ps j) c y z w (fun _ => rfl)]
    exact ((mul_iff hR _ _).mpr (hW i hi).symm).symm
  · rintro ⟨j,Y,hv,he,hr,hW⟩
    obtain ⟨Y',w,rfl⟩ := split_values Y
    obtain ⟨y,z,rfl⟩ := split_values Y'
    obtain ⟨_,hz,hw⟩ := (compiled_run B R (ps j) c y z w).mp hr
    refine ⟨j,z,hv,he,hz,fun i hi => ?_⟩
    have heq := (hW i hi).trans (compiled_points B R (ps j) c y z w hw i)
    exact ((mul_iff hR _ _).mp heq.symm).symm

end Feasibility.Survivors.Trial.ScaleBox
