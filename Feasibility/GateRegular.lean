import Feasibility.GateSigns
import Feasibility.GateBarrier

/-!
# Analytic charts of actual triangular circuits

The independent variables are a vector of free coordinates and a vector of
gate outputs. Affine sources allow both fixed parameters and variable inputs.
The same polynomial guard conditions that enforce the recorded signs give
the augmented rank condition on the entire guarded level.
-/
noncomputable section
namespace Feasibility
open BlockWitness Function

theorem Grid.Poly.of_linear {I : Type} [Fintype I] (A : (I → ℝ) →ₗ[ℝ] ℝ) :
    Grid.Poly 1 (fun x => A x) := by
  classical
  let v := fun i j : I => if i = j then (1:ℝ) else 0
  have e (x : I → ℝ) : A x = ∑ i, A (v i) * x i := by
    conv => lhs; rw [pi_eq_sum_univ x,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
  rw [funext e]
  exact Grid.Poly.sum _ (fun i _ => (Grid.Poly.var i).scale _)

namespace Gate
theorem augmented {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ V] {F : U × V → V} (x : U × V)
    (hf : AnalyticAt ℝ F x)
    (hb : Bijective (fderiv ℝ (fun y => F (x.1,y)) x.2)) :
    Bijective (fderiv ℝ (fun z => (z.1,F z)) x) := by
  let A := fderiv ℝ F x
  let M := (ContinuousLinearMap.fst ℝ U V).prod A
  have hM : HasFDerivAt (fun z => (z.1,F z)) M x :=
    hasFDerivAt_fst.prodMk hf.differentiableAt.hasFDerivAt
  rw [hM.fderiv]
  have ha := hf.differentiableAt.hasFDerivAt.comp x.2
    ((hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id x.2))
  change Bijective (fderiv ℝ (F ∘ fun y => (x.1,id y)) x.2) at hb
  rw [ha.fderiv] at hb
  have hi : Injective M.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,v⟩ hv
    change (u,A (u,v)) = (0,0) at hv
    obtain ⟨rfl,hv⟩ := Prod.mk.inj hv
    have hz : v = 0 := hb.injective (by rw [map_zero]; exact hv)
    rw [hz]; rfl
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

namespace Circuit

variable {σ ι : Type} {r p a n m D : ℕ}

/-- Independent source wires can be constants or affine functions of u. -/
structure Sources (σ : Type) (r : ℕ) where
  A : σ → Vec r →L[ℝ] ℝ
  b : σ → ℝ

abbrev Layout (p r n : ℕ) := Vec p ≃L[ℝ] Vec r × (Fin n → ℝ)
def coords (p : ℕ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)
def input (e : Layout p r n) (x : Vec p) := (e x).1

variable (C : Circuit σ ι n a) (L : ι → Graph (Fin a) m D) (q : Fin n → Code m D)
  (e : Layout p r n) (v : Sources σ r)

def Sources.read (u : Vec r) (j : σ) := v.A j u + v.b j
def Sources.values (z : Vec r × (Fin n → ℝ)) := Sum.elim (v.read z.1) z.2
def Sources.wires (x : Fin p → ℝ) := v.values (e ((coords p).symm x))

theorem Sources.analytic (z : Vec r × (Fin n → ℝ)) (i : σ ⊕ Fin n) :
    AnalyticAt ℝ (fun t => v.values t i) z := by
  cases i with
  | inl j => exact (((v.A j).analyticAt z.1).comp analyticAt_fst).add analyticAt_const
  | inr j => exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
      j).analyticAt z.2).comp analyticAt_snd

theorem Sources.affine (i : σ ⊕ Fin n) : Grid.Poly 1 (fun x => v.wires e x i) := by
  let A := (e.toContinuousLinearMap.comp (coords p).symm.toContinuousLinearMap)
  cases i with
  | inl j =>
    let f := (v.A j).comp ((ContinuousLinearMap.fst ℝ _ _).comp A)
    exact (Grid.Poly.of_linear f.toLinearMap).add
      ((Grid.Poly.const (v.b j)).up (Nat.zero_le _))
  | inr j =>
    let f := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp A)
    exact Grid.Poly.of_linear f.toLinearMap

theorem input_analytic (x : Vec p) : AnalyticAt ℝ (input e) x :=
  analyticAt_fst.comp (e.analyticAt x)

def equationMap (z : Vec r × (Fin n → ℝ)) := equations C L q (v.read z.1) z.2
def vectorMap (x : Vec p) : Vec n := (coords n).symm (equationMap C L q v (e x))

theorem equation_analytic (z : Vec r × (Fin n → ℝ)) :
    AnalyticAt ℝ (equationMap C L q v) z := by
  exact AnalyticAt.pi (f := fun i z => equationMap C L q v z i)
    (fun i => (poly C L q i).analytic_comp v.values z (v.analytic z))

theorem vector_analytic (x : Vec p) : AnalyticAt ℝ (vectorMap C L q e v) x :=
  ((coords n).symm.analyticAt _).comp
    ((equation_analytic C L q v _).comp (e.analyticAt x))

theorem transported {U V X Y : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : U × V → V)
    (a : X ≃L[ℝ] U × V) (b : V ≃L[ℝ] Y) (x : X)
    (hf : AnalyticAt ℝ F (a x))
    (h : Bijective (fderiv ℝ (fun y => F ((a x).1,y)) (a x).2)) :
    Bijective (fderiv ℝ (fun y => ((a y).1,b (F (a y)))) x) := by
  let G (z : U × V) := (z.1,F z)
  have hb : Bijective (fderiv ℝ G (a x)) := augmented (a x) hf h
  let T := (ContinuousLinearMap.id ℝ U).prodMap b.toContinuousLinearMap
  have ht : Bijective T := bijective_id.prodMap b.bijective
  have hg : HasFDerivAt G (fderiv ℝ G (a x)) (a x) :=
    (analyticAt_fst.prod hf).differentiableAt.hasFDerivAt
  have hd := T.hasFDerivAt.comp x (hg.comp x a.hasFDerivAt)
  change Bijective (fderiv ℝ (⇑T ∘ G ∘ ⇑a) x)
  rw [hd.fderiv]
  exact ht.comp (hb.comp a.bijective)

theorem full_rank (hC : Earlier C) (x : Vec p)
    (hg : ∀ j, 0 < guard C L q j (v.values (e x))) :
    Bijective (fderiv ℝ (fun y => (input e y,vectorMap C L q e v y)) x) := by
  apply transported (equationMap C L q v) e (coords n).symm x (equation_analytic C L q v _)
  exact bijective C L hC q (v.read (e x).1) (e x).2 (regular_guard C L q _ _ hg)

end Circuit
end Gate
end Feasibility
