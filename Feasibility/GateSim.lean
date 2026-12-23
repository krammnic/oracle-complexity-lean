import Feasibility.GateForced

/-!
# Exact simulation of stopped runs

The path compiler needs only to compute the forced replies, route the
machine operations and query coordinates, and verify strict rejection.
The assembled program handles unused paths, table consistency and all
comparisons with older queries. Neither implication assumes that a run
is regular or that its sign pattern contains an open set.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Gate BlockWitness FixedReplay

variable {d r n q h g a m D k L u b m₀ D₀ : ℕ} {ι κ S : Type}
  {ℓ : ℝ} {T : Mat d} {R : Request d (Vec n) S} {step : S → Action (Vec n) S}

def Image.Implements (I : Image d r n q h g a ι) (lib : ι → Graph (Fin a) m D)
    (P : Path n q u b κ) (tiny : κ → Graph (Fin b) m₀ D₀) (bound : 2*d ≤ n)
    (ha : Admissible R T ℓ r q) (hd : d=2*r) (A : Slots (Vec n) k) (J : Fin q → Label d k) :=
  ∀ w z W,
    let C := forced bound T ℓ (centroid R.body) A J (ha.reconstruct hd w z) (Cube.noisyVector w)
    I.Maps lib w (ha.frozen hd w) z P.length W ↔
      ∃ y, P.Run tiny C y ∧
        (∀ i : Fin q, i.val < P.length → P.queries C y i = W i) ∧
        (∀ i : Fin q, i.val < P.length → Reject (C i) (W i))

/-- A path may require a fixed overhead in gates beyond the scalar
steps charged to the machine, for example to transform the query
coordinates when the outer radius is not one. -/
def RealizesBound (paths : Fin L → Path n q u a ι) (lib : ι → Graph (Fin a) m D)
    (step : S → Action (Vec n) S) (start : S) (cap : ℕ) :=
  ∀ (C : ℕ → Cut (Vec n)) (W : ℕ → Vec n) (l : ℕ), l ≤ q →
    (Finished step start cap q W C l ↔
      ∃ j y, (paths j).valid ∧ (paths j).length = l ∧
        (paths j).Run lib (fun i => C i) y ∧
        ∀ i : Fin q, i.val < l → W i = (paths j).queries (fun i => C i) y i)

section Flexible
variable {t : ℕ} (P : Fin L → Path n q t b κ) (A : Slots (Vec n) k)
  (F : Fin L → (Fin q → Label d k) → Image d r n q h g a ι)
  (lib : ι → Graph (Fin a) m D) (tiny : κ → Graph (Fin b) m₀ D₀)
  (bound : 2*d ≤ n) (ha : Admissible R T ℓ r q) (hd : d=2*r)
  (hen : Enumerates A R.table) (hp : RealizesBound P tiny step R.state (d*q))
  (hf : ∀ j J, (F j J).Implements lib (P j) tiny bound ha hd A J)

include hen hp hf in
theorem assembled_bound :
    (assembled P A (ha.frozen hd) F).Realizes lib step bound ha hd := by
  intro w z
  rw [replay_iff hen,assembled_iff]
  let b₀ := Cube.noisyVector w
  let z₀ := ha.reconstruct hd w z
  let c := centroid R.body
  let v := ha.frozen hd w
  let M := menu bound T ℓ b₀ z₀ c
  constructor
  · rintro ⟨J,hJ⟩
    let C := forced bound T ℓ c A J z₀ b₀
    obtain ⟨W,l,hl,ht,hc⟩ := accepted_force hJ
    obtain ⟨j,y,hv,rfl,hy,hq⟩ := (hp (stream C) W l hl).mp ht
    rw [stream_fun] at hy hq
    have hr (i : Fin q) (hi : i.val < (P j).length) : Reject (C i) (W i) := by
      have hh : Reject (stream C i) (W i) := hc.reject ha hen i hi
      rwa [stream_fin] at hh
    obtain ⟨t,he,heq⟩ := (hf j J w z (fun i => W i)).mpr
      ⟨y,hy,fun i hi => (hq i hi).symm,hr⟩
    let x := (layout r g).symm (z,t)
    refine ⟨j,J,t,hv,he,?_⟩
    have hc' : Checked A M J (fun i => (F j J).points w v i x) (stream C) (P j).length := by
      apply hc.transfer _ (fun _ _ => rfl)
      intro i hi
      rw [Image.points_fin]
      exact heq i hi
    exact ((checked_iff A M J _ ((F j J).points_analytic w v) _ _ x).mp hc').2
  · rintro ⟨j,J,t,hv,he,hc⟩
    let C := forced bound T ℓ c A J z₀ b₀
    let x := (layout r g).symm (z,t)
    let W := fun i => (F j J).points w v i x
    obtain ⟨y,hy,hq,hr⟩ := (hf j J w z (fun i => W i)).mp
      ⟨t,he,fun i _ => by simp only [W,Image.points_fin]; rfl⟩
    refine ⟨J,W,stream C,(P j).length,(P j).le,?_,?_⟩
    · apply (hp _ _ _ (P j).le).mpr
      rw [stream_fun]
      exact ⟨j,y,hv,rfl,hy,fun i hi => (hq i hi).symm⟩
    · apply (checked_iff A M J _ ((F j J).points_analytic w v) _ _ x).mpr
      refine ⟨fun i hi => ?_,hc⟩
      rw [stream_fin]
      exact forced_reply i (W i) (hr i hi)

end Flexible

variable (P : Fin L → Path n q (d*q) b κ) (A : Slots (Vec n) k)
  (F : Fin L → (Fin q → Label d k) → Image d r n q h g a ι)
  (lib : ι → Graph (Fin a) m D) (tiny : κ → Graph (Fin b) m₀ D₀)
  (bound : 2*d ≤ n) (ha : Admissible R T ℓ r q) (hd : d=2*r)
  (hen : Enumerates A R.table) (hp : RealizesPaths P tiny step R.state)
  (hf : ∀ j J, (F j J).Implements lib (P j) tiny bound ha hd A J)

include hen hp hf in
theorem assembled_realizes :
    (assembled P A (ha.frozen hd) F).Realizes lib step bound ha hd :=
  assembled_bound P A F lib tiny bound ha hd hen hp hf

end Feasibility.Survivors.Trial
