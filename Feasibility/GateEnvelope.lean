import Feasibility.GatePipeline
import Feasibility.GateSim
import Feasibility.BlockCubePost

/-! # Attaching the forced reply and rejection circuits to a word path -/
noncomputable section
namespace Feasibility.Survivors.Trial.Raw
open Gate Gate.Circuit BlockWitness FixedReplay
variable {d n r q a g m D k t : ℕ} {ι S : Type} {T : Mat d} {ℓ : ℝ}
  {R : Request d (Vec n) S} {lib : ι → Graph (Fin a) m D}
  (p : Fin q → Coeff n) (E : Circuit (Arithmetic.Before d n q) ι g a)
  (out : Wire n q → Arithmetic.Before d n q ⊕ Fin g)

def first := route E (fun _ _ => enter p)
def outputs := Sum.map (enter p) id ∘ out

theorem first_iff (A b : Vec d) (C : Fin q → Cut (Vec n)) :
    (∃ y, Run (first p E) lib (read A b) y ∧ claims (outputs p out) (read A b) y = C) ↔
    (∃ y, Run E lib (Arithmetic.before p A b) y ∧ ∀ i, Sum.elim (Arithmetic.before p A b) y
      (out i) = Arithmetic.value (C i.1) i.2) := by
  apply exists_congr
  intro y
  rw [first,route_run E _ lib (Arithmetic.before p A b) _ _ (fun _ _ i _ => enter_eq A b p i)]
  apply and_congr_right
  intro _
  have he (i) : value (read A b) y (outputs p out i) =
      Sum.elim (Arithmetic.before p A b) y (out i) := by
    unfold outputs
    rw [Function.comp_apply]
    cases out i with
    | inl j => exact enter_eq A b p j
    | inr => rfl
  constructor
  · intro hh
    subst C
    rintro ⟨i,_|j⟩ <;> exact (he _).symm
  · intro hh
    funext i
    apply Arithmetic.value_ext
    intro j
    cases j with
    | none => exact (he (i,none)).trans (hh _)
    | some j => exact (he (i,some j)).trans (hh _)

def traceSize (n q t : ℕ) := ((n+n*q)+t)+(n*q+q)

variable (B : Basic lib) (bound : 2*d ≤ n) (ha : Admissible R T ℓ r q) (hd : d=2*r)
    (A : Slots (Vec n) k) (J : Fin q → Label d k) (P : Path n q t a ι)

def coefficients (bound : 2*d ≤ n) (T : Mat d) (ℓ : ℝ) (c : Space d)
    (A : Slots (Vec n) k) (J : Fin q → Label d k) :=
  fun i => advice bound T ℓ c A (J i)

variable (hE : Earlier E)
include B hE in
theorem assemble_path
    (hp : ∀ z b C, (∃ y, Run E lib (Arithmetic.before p z b) y ∧
      ∀ i, Sum.elim (Arithmetic.before p z b) y (out i) = Arithmetic.value (C i.1) i.2) ↔
        C = forced bound T ℓ (centroid R.body) A J z b) :
    ∃ I : Image d r n q (((g+t)+(n*q+q))*a) ((g+t)+(n*q+q)) a ι,
      I.Implements lib P lib bound ha hd A J := by
  let θ := order hd ha.size
  let F := first p E
  let O := outputs p out
  let Z := Arithmetic.post B n q P.length
  have hf : Earlier F := route_ordered E _ hE
  have hz : Earlier Z := Arithmetic.post_earlier B _ _ _
  refine ⟨makeImage θ (pipeline F O P Z) (pipeline_ordered _ _ _ _ hf hz)
    (points O P (n*q+q)),?_⟩
  intro w z W
  rw [maps]
  let v := ha.frozen hd w
  let b := Cube.noisyVector w
  let C := forced bound T ℓ (centroid R.body) A J (join θ v z) b
  exact pipeline_maps F O P Z lib (join θ v z) b C
    (fun C' => (first_iff p E out _ _ C').trans (hp _ _ C'))
    (fun W => Arithmetic.post_iff B P.length C W) W

end Feasibility.Survivors.Trial.Raw
