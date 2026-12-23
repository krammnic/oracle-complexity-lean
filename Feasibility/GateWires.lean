import Feasibility.GateBarrier
import Feasibility.BlockLift

/-!
# A triangular, bounded-degree graph for the rational barrier

The first variable stores the reciprocal of the quadratic denominator.
At each subsequent step we multiply the numerator by just one guard,
and clear only the new denominator factor. In particular the degree
of each equation is independent of the length of the guard list.
-/

noncomputable section
namespace Feasibility.Gate.Wires
open BlockWitness Grid
variable {n p : ℕ} (P : Fin n → (Fin p → ℝ) → ℝ) (D : ℕ)

def eval (x : Vec p) : Vec (n+1) :=
  (WithLp.equiv 2 _).symm (fun i : Fin (n+1) =>
    (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), P j x) /
      radial x ^ (i.val * D + 1))

theorem eval_apply (x : Vec p) (i : Fin (n+1)) : eval P D x i =
    (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), P j x) /
      radial x ^ (i.val * D + 1) := rfl

def eqs (x : Vec p) (z : Vec (n+1)) : Vec (n+1) :=
  (WithLp.equiv 2 _).symm (Fin.cases (motive := fun _ => ℝ) (z 0 * radial x - 1)
    (fun i => z i.succ * radial x ^ D - z i.castSucc * P i x))

@[simp] theorem first (x : Vec p) (z : Vec (n+1)) :
    eqs P D x z 0 = z 0 * radial x - 1 := rfl

@[simp] theorem step (x : Vec p) (z : Vec (n+1)) (i : Fin n) :
    eqs P D x z i.succ = z i.succ * radial x ^ D - z i.castSucc * P i x := by
  simp [eqs]

theorem solved (x : Vec p) : eqs P D x (eval P D x) = 0 := by
  have hr := (radial_pos x).ne'
  apply PiLp.ext
  intro i
  cases i using Fin.cases with
  | zero => simp [eval, hr]
  | succ i =>
    have he : Finset.univ.filter (fun j : Fin n => j.val < i.succ.val) =
        insert i (Finset.univ.filter (fun j : Fin n => j.val < i.castSucc.val)) := by
      ext j
      simp [Fin.ext_iff]
      omega
    rw [step]
    rw [eval_apply, eval_apply, he, Finset.prod_insert (by simp :
      i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.castSucc.val))]
    simp only [
      Fin.val_succ, Fin.coe_castSucc, PiLp.zero_apply]
    rw [show (i.val+1)*D+1 = i.val*D+1+D by ring, pow_add]
    field_simp
    ring

theorem inj (x : Vec p) : Function.Injective (eqs P D x) := by
  intro z w h
  have he (i) := congrArg (fun a : Vec (n+1) => a i) h
  apply PiLp.ext
  intro i
  induction i using Fin.induction with
  | zero => exact mul_right_cancel₀ (radial_pos x).ne' (sub_left_inj.mp (he 0))
  | succ i ih =>
    have ht := he i.succ
    simp only [step, ih, sub_left_inj] at ht
    exact mul_right_cancel₀ (pow_ne_zero D (radial_pos x).ne') ht

theorem nonsingular (x : Vec p) (z : Vec (n+1)) :
    Function.Bijective (fderiv ℝ (eqs P D x) z) := by
  let L : Vec (n+1) →ₗ[ℝ] Vec (n+1) := {
    toFun := fun w => eqs P D x w - eqs P D x 0
    map_add' := by
      intro a b
      apply PiLp.ext
      intro i
      cases i using Fin.cases <;> simp <;> ring
    map_smul' := by
      intro a b
      apply PiLp.ext
      intro i
      cases i using Fin.cases <;> simp <;> ring }
  have hi : Function.Injective L := fun _ _ h => inj P D x (sub_left_inj.mp h)
  have hd : HasFDerivAt (eqs P D x) L.toContinuousLinearMap z := by
    convert (L.toContinuousLinearMap.hasFDerivAt (x := z)).add_const (eqs P D x 0) using 1
    funext w
    exact (sub_add_cancel (eqs P D x w) _).symm
  rw [hd.fderiv]
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

variable {D}
def build (hP : ∀ i, Grid.Poly D (P i)) :
    BlockWitness.Wires p (n+1) (score P D) where
  eval := eval P D
  equations y := eqs P D y.1 y.2
  out := Fin.last n
  cont := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm.continuous.comp
      (f := fun x : Vec p => fun i => eval P D x i)
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((Finset.analyticAt_prod (Finset.univ.filter (fun j : Fin n => j.val < i.val))
      (f := fun j (y : Vec p) => P j y)
      (fun j _ => (hP j).analytic_comp (fun y : Vec p => fun k => y k) x
        (fun k => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) k).analyticAt x))).div
      ((radial_at x).pow (i.val * D + 1)) (pow_ne_zero _ (radial_pos x).ne')).continuousAt
  smooth := by
    intro y
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm.contDiff.contDiffAt.comp y
      (f := fun a : Vec p × Vec (n+1) => fun i => eqs P D a.1 a.2 i)
    apply contDiffAt_pi.mpr
    intro i
    have h (i : Fin (n+1)) : AnalyticAt ℝ (fun a : Vec p × Vec (n+1) => a.2 i) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n+1)) i).comp
        (ContinuousLinearMap.snd ℝ _ _)).analyticAt y
    have hf := (ContinuousLinearMap.fst ℝ (Vec p) (Vec (n+1))).analyticAt y
    have hr := (radial_at y.1).comp hf
    cases i using Fin.cases with
    | zero => exact (((h 0).mul hr).sub analyticAt_const).contDiffAt
    | succ i =>
      simp only [step]
      exact (((h i.succ).mul (hr.pow D)).sub ((h i.castSucc).mul
        (((hP i).analytic_comp (fun x : Vec p => fun k => x k) y.1
          (fun k => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) k).analyticAt _)).comp hf))).contDiffAt
  graph x z := by rw [← solved P D x]; exact (inj P D x).eq_iff
  rank x := nonsingular P D x _
  value x := by simp [eval, score, numerator, Fin.isLt]

end Feasibility.Gate.Wires
