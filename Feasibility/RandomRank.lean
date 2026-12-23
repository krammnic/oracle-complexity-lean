import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Filter Topology

/-!
The differential rank argument for one fixed list of tests in the randomized
arithmetic lower bound.  We work with coordinate derivatives.  The shared
control vector includes the multipliers used to normalize the tests.
-/

namespace Feasibility.RandomRank

abbrev V (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Fin d → Fin d → ℝ
variable {d r p : ℕ}

def outer (b v : V d) : Mat d := fun i j => b i * v j

/-- Independence of the all-pairs row products, allowing different right-hand vectors
for each row. -/
theorem outer_independent {b : Fin d → V d} {v : Fin d → Fin r → V d}
    (hb : LinearIndependent ℝ b) (hv : ∀ l, LinearIndependent ℝ (v l)) :
    LinearIndependent ℝ (fun a : Fin d × Fin r => outer (b a.1) (v a.1 a.2)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  have hz (j : Fin d) : ∑ l, (∑ k, c (l,k) * v l k j) • b l = 0 := by
    funext i
    have hij := congrFun (congrFun hc i) j
    rw [Fintype.sum_prod_type] at hij
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, outer,
      Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using hij
  apply Fintype.linearIndependent_iff.mp (hv a.1) (fun k => c (a.1,k)) _ a.2
  funext j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
    Fintype.linearIndependent_iff.mp hb _ (hz j) a.1

def observed (M : Mat d) (b : V d) (η : ℝ) (g : V d) : V d :=
  fun j => -(∑ i, M i j * b i) + η * g j

def mixed (b : V d) (η : ℝ) (A : Mat d → V p) (φ : V d × V p → ℝ)
    (x : Mat d × V d) : ℝ := φ (observed x.1 b η x.2, A x.1)

def unitMat (i j : Fin d) : Mat d :=
  fun l k => if i = l then (Pi.single j (1 : ℝ) : V d) k else 0

def noiseGrad (D : Mat d × V d →L[ℝ] ℝ) : V d :=
  fun j => D (0, Pi.single j 1)

def matrixGrad (D : Mat d × V d →L[ℝ] ℝ) : Mat d :=
  fun i j => D (unitMat i j, 0)

def influence (η : ℝ) (D : Mat d →L[ℝ] V p) : (V p →ₗ[ℝ] ℝ) →ₗ[ℝ] Mat d where
  toFun c i j := c (D (η • unitMat i j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrict (D : V d × V p →L[ℝ] ℝ) : V p →ₗ[ℝ] ℝ :=
  D.toLinearMap.comp (LinearMap.inr ℝ _ _)

private theorem pair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {x : E} {y : F}
    (h : HasDerivAt f x 0) (k : HasDerivAt g y 0) :
    HasDerivAt (fun t => (f t, g t)) (x,y) 0 := by
  simpa using (h.hasFDerivAt.prodMk k.hasFDerivAt).hasDerivAt

/-- Differentiating a path that leaves the input observation invariant removes
all direct contributions from the unknown matrix and the Gaussian noise. -/
theorem cancellation {M : Mat d} {b g : V d} {η : ℝ} {A : Mat d → V p}
    {φ : V d × V p → ℝ} {DA : Mat d →L[ℝ] V p} {Dφ : V d × V p →L[ℝ] ℝ}
    {DQ : Mat d × V d →L[ℝ] ℝ}
    (hA : HasFDerivAt A DA M) (hφ : HasFDerivAt φ Dφ (observed M b η g, A M))
    (hQ : HasFDerivAt (mixed b η A φ) DQ (M,g)) :
    outer b (noiseGrad DQ) + η • matrixGrad DQ = influence η DA (restrict Dφ) := by
  funext i j
  let H := η • unitMat i j
  let w : V d := b i • (Pi.single j 1 : V d)
  have hinv (t : ℝ) : observed (M + t • H) b η (g + t • w) = observed M b η g := by
    funext k
    simp [observed, H, w, unitMat, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite]
    ring
  have hs : HasDerivAt (fun t : ℝ => M + t • H) H 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add M
  have ht : HasDerivAt (fun t : ℝ => g + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add g
  have ha := hA.comp_hasDerivAt_of_eq 0 hs (by simp)
  have h₁ := hQ.comp_hasDerivAt_of_eq 0 (pair hs ht) (by simp)
  have h₂ := hφ.comp_hasDerivAt_of_eq 0 (pair (hasDerivAt_const (0:ℝ) (observed M b η g)) ha)
    (by simp)
  simp only [Function.comp_def, mixed, hinv] at h₁ h₂
  have e := h₁.unique h₂
  have eq : (H,w) = b i • ((0 : Mat d), (Pi.single j 1 : V d)) +
      η • (unitMat i j, (0 : V d)) := by simp [H, w, Prod.smul_mk]
  rw [eq, map_add, map_smul, map_smul] at e
  exact e

/-- If all normalized partial matrix derivatives, after multiplication by the
scale, tend to zero, then the limiting independent gradients cost at least
`d*r` controls. Openness of linear independence avoids choosing a limit of
the control spaces themselves. -/
theorem rank {b : Fin d → V d} {u : Fin r → V d} {v : Fin d → Fin r → V d}
    {M : Mat d} {η : ℕ → ℝ} {A : ℕ → Mat d → V p}
    {φ : ℕ → Fin d → Fin r → V d × V p → ℝ}
    {DA : ℕ → Mat d →L[ℝ] V p} {Dφ : ℕ → Fin d → Fin r → V d × V p →L[ℝ] ℝ}
    {DQ : ℕ → Fin d → Fin r → Mat d × V d →L[ℝ] ℝ}
    (hb : LinearIndependent ℝ b) (hv : ∀ l, LinearIndependent ℝ (v l))
    (hA : ∀ᶠ n in atTop, HasFDerivAt (A n) (DA n) M)
    (hφ : ∀ᶠ n in atTop, ∀ l k, HasFDerivAt (φ n l k) (Dφ n l k)
        (observed M (b l) (η n) (u k), A n M))
    (hQ : ∀ᶠ n in atTop, ∀ l k, HasFDerivAt (mixed (b l) (η n) (A n) (φ n l k))
        (DQ n l k) (M,u k))
    (hm : ∀ l k, Tendsto (fun n => η n • matrixGrad (DQ n l k)) atTop (𝓝 0))
    (hg : ∀ l k, Tendsto (fun n => noiseGrad (DQ n l k)) atTop (𝓝 (v l k))) :
    d * r ≤ p := by
  let c (n : ℕ) (a : Fin d × Fin r) := restrict (Dφ n a.1 a.2)
  let T (n : ℕ) := influence (η n) (DA n)
  have ht : Tendsto (fun n => T n ∘ c n) atTop
      (𝓝 (fun a : Fin d × Fin r => outer (b a.1) (v a.1 a.2))) := by
    apply tendsto_pi_nhds.mpr
    rintro ⟨l,k⟩
    have hg' : Tendsto (fun n => outer (b l) (noiseGrad (DQ n l k))) atTop
        (𝓝 (outer (b l) (v l k))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp (hg l k) j)
    have ht' := hg'.add (hm l k)
    rw [add_zero] at ht'
    apply ht'.congr'
    filter_upwards [hA, hφ, hQ] with n ha hp hq
    exact cancellation ha (hp l k) (hq l k)
  obtain ⟨n,hn⟩ := (ht.eventually (outer_independent hb hv).eventually).exists
  have hc : LinearIndependent ℝ (c n) := LinearIndependent.of_comp (T n) hn
  simpa only [Fintype.card_prod, Fintype.card_fin, Module.finrank_linearMap_self, V,
    Module.finrank_pi] using hc.fintype_card_le_finrank

theorem control_count {h m : ℕ} (hm : m ≤ r) (ht : d * r ≤ h + m) :
    (d-1) * r ≤ h := by
  rw [Nat.sub_mul, one_mul]
  omega

end Feasibility.RandomRank
