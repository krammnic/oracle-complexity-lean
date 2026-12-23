import Feasibility.GridCoords
import Feasibility.BlockLines

/-! # From joint equations to a common covering of the projected regular witnesses -/
noncomputable section
namespace Feasibility.BlockWitness
open Module Filter Topology

namespace Coords
variable {I J X Y : Type}
    [Fintype I] [Fintype J] [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : X ≃ₗ[ℝ] (I → ℝ)) (v : Y ≃L[ℝ] (J → ℝ)) (f : X → Y)

def rep (x : I → ℝ) := v (f (u.symm x))

theorem line (z : X) (w : X) (h : Differentiable ℝ (rep u v f)) :
    HasDerivAt (fun t : ℝ => f (z + t • w))
      (v.symm (fderiv ℝ (rep u v f) (u z) (u w))) 0 := by
  have hv : HasDerivAt (fun t : ℝ => u z + t • u w) (u w) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (u w)).const_add (u z)
  have hh := (h (u z)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  have h' := v.symm.hasFDerivAt.comp_hasDerivAt 0 hh
  simpa only [Function.comp_def, rep, map_add, map_smul, LinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.coe_coe] using h'

theorem onto (z : X) (h : Differentiable ℝ (rep u v f)) {A : X →ₗ[ℝ] Y}
    (ha : ∀ w, HasDerivAt (fun t : ℝ => f (z + t • w)) (A w) 0)
    (hs : Function.Surjective A) :
    Function.Surjective (fderiv ℝ (rep u v f) (u z)) := by
  intro y
  obtain ⟨w,hw⟩ := hs (v.symm y)
  exact ⟨u w, v.symm.injective (((line u v f z w h).unique (ha w)).trans hw)⟩

end Coords

open Coords
/-- A finite collection of actual functions with a polynomial certificate
in linear coordinates. Hidden inputs include the shared advice and tilt. -/
structure System (d r h p c B D : ℕ) where
  eqn : Fin B → Variables d r h (LocalPair p c) → Equations d r (LocalPair p c)
  degree : ∀ b j, Grid.Poly D (fun x => rep (input d r h p c) (out d r p c) (eqn b) x j)

namespace System
variable {d r h p c B D k : ℕ} (s : System d r h p c B D)

def relation : ZeroFamily d r h p c :=
  fun U bvec J => ∃ b z, z.1 = U ∧ z.2.2.1 = bvec ∧ s.eqn b z = 0 ∧
    Differential.OnLines (s.eqn b) z J

def map (b : Fin B) := rep (input d r h p c) (out d r p c) (s.eqn b)

theorem diff (b : Fin B) : Differentiable ℝ (s.map b) :=
  differentiable_pi.mpr fun j => (s.degree b j).smooth.differentiable le_rfl

theorem onLines (b : Fin B) (z : Variables d r h (LocalPair p c)) :
    ∃ J, Differential.OnLines (s.eqn b) z J := by
  let u := input d r h p c
  let v := out d r p c
  let A := (v.symm.toLinearEquiv.toLinearMap).comp
    ((fderiv ℝ (s.map b) (u z)).toLinearMap.comp u.toLinearMap)
  exact ⟨A, fun w => line u v (s.eqn b) z w (s.diff b)⟩

theorem regular {U : Mat d} {bvec : Fin r → Vec d}
    (hreg : projectedRegular s.relation k U bvec) :
    ∃ b x, Grid.Regular (s.map b) x ∧ ∀ i, x (.inl i) = point U bvec i := by
  obtain ⟨J,⟨b,z,rfl,rfl,hz,ha⟩,hs,_⟩ := hreg
  refine ⟨b, input d r h p c z, ⟨?_,?_⟩, visible z⟩
  · simp [map,rep,hz]
  · exact onto _ _ _ z (s.diff b) ha hs

def varCount (d r h p c : ℕ) := Fintype.card (InCoord d r h p c)
def capacity (d r h p c B D k : ℕ) (ρ : ℝ) :=
  B * (3*(2*D+1))^varCount d r h p c * ⌈5/ρ⌉₊^k

theorem covering {ρ : ℝ} (hρ : 0 < ρ) (hd : d = 2*r)
    (hk : k + r^2 = d^2 + d*r+h+r) :
    ∃ (fiber : ℕ → Set (Point d r)) (grid : ℕ → Fin (capacity d r h p c B D k ρ) → Point d r),
      (∀ U bvec, projectedRegular s.relation k U bvec → ∀ᶠ j in atTop,
        ∃ z ∈ fiber j, Close ρ (point U bvec) z) ∧
      (∀ j z, z ∈ fiber j → (∀ i, |z i| ≤ 2) → ∃ i, Close ρ z (grid j i)) := by
  obtain ⟨f,g,ha,hc⟩ := Grid.uniform s.map Sum.inl s.degree (Coords.dim p c hd hk) hρ
  refine ⟨f,g,?_,hc⟩
  intro U bvec hr
  obtain ⟨b,x,hx,hp⟩ := s.regular hr
  filter_upwards [ha b x hx] with j hj
  obtain ⟨z,hz,he⟩ := hj
  exact ⟨z,hz,fun i => by rw [← hp i]; exact he i⟩

end System
end Feasibility.BlockWitness
