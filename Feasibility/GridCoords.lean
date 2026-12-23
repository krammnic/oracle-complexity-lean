import Feasibility.GridCover
import Feasibility.BlockReduction

/-! # Linear coordinates exposing the matrix and trial columns -/
noncomputable section
namespace Feasibility.BlockWitness
open Module

abbrev Visible (d r : ℕ) := Fin d × Fin d ⊕ Fin r × Fin d
abbrev Hidden (_d r h p c : ℕ) :=
  (Fin r → LocalPair p c) × Vec h × Vec r × (Fin r → Vec r)
abbrev InCoord (d r h p c : ℕ) :=
  Visible d r ⊕ Fin (r*(p+c)+h+r+r*r)
abbrev OutCoord (d r p c : ℕ) := Fin (r*(p+c)+r*d)

namespace Coords
variable {d r h p c : ℕ}

def hidden (d r h p c : ℕ) :
    Hidden d r h p c ≃ₗ[ℝ] (Fin (r*(p+c)+h+r+r*r) → ℝ) :=
  LinearEquiv.ofFinrankEq _ _ (by
    simp only [Hidden,LocalPair,Vec,finrank_prod,finrank_euclideanSpace_fin,
      finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      finrank_self]; ring)

def out (d r p c : ℕ) : Equations d r (LocalPair p c) ≃L[ℝ] (OutCoord d r p c → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [OutCoord,Equations,LocalPair,Vec,finrank_prod,finrank_euclideanSpace_fin,
      finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,finrank_self]
    ring)

def pack (d r h p c : ℕ) :
    Variables d r h (LocalPair p c) →ₗ[ℝ] (InCoord d r h p c → ℝ) where
  toFun z := Sum.elim (point z.1 z.2.2.1) (hidden d r h p c (z.2.1,z.2.2.2))
  map_add' := by
    intro x y
    funext i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|q)
    · rfl
    · rfl
    · exact congrFun (map_add (hidden d r h p c) (x.2.1,x.2.2.2) (y.2.1,y.2.2.2)) q
  map_smul' := by
    intro t x
    funext i
    rcases i with ((⟨i,j⟩|⟨i,j⟩)|q)
    · rfl
    · rfl
    · exact congrFun (map_smul (hidden d r h p c) t (x.2.1,x.2.2.2)) q

theorem injective : Function.Injective (pack d r h p c) := by
  intro x y hxy
  have he : (x.2.1,x.2.2.2) = (y.2.1,y.2.2.2) :=
    (hidden d r h p c).injective (funext fun i => congrFun hxy (Sum.inr i))
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  refine Prod.ext ?_ (Prod.ext ha (Prod.ext ?_ hb))
  · apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact PiLp.ext fun j => congrFun hxy (.inl (.inl (i,j)))
  · exact funext fun i => PiLp.ext fun j => congrFun hxy (.inl (.inr (i,j)))

def input (d r h p c : ℕ) :
    Variables d r h (LocalPair p c) ≃ₗ[ℝ] (InCoord d r h p c → ℝ) :=
  LinearEquiv.ofBijective (pack d r h p c) ⟨injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp only [Variables,LocalPair,InCoord,Visible,Mat,Vec,finrank_prod,finrank_linearMap,
        finrank_euclideanSpace_fin,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,smul_eq_mul,finrank_self]
      ring)).mp injective⟩

theorem visible (z : Variables d r h (LocalPair p c)) (i : Visible d r) :
    input d r h p c z (.inl i) = point z.1 z.2.2.1 i := rfl

theorem dim (p c : ℕ) {k : ℕ} (hd : d = 2*r)
    (hk : k + r^2 = d^2 + d*r+h+r) :
    Fintype.card (InCoord d r h p c) = Fintype.card (OutCoord d r p c) + k := by
  simp only [InCoord,Visible,OutCoord,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod]
  subst d
  linarith only [hk]

end Coords
end Feasibility.BlockWitness
