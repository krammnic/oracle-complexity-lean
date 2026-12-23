import Feasibility.BlockCubeNoise

/-!
# Coordinates for padded graph queries

Read the first two d-blocks of an arbitrary ambient query. A cut in
the product space is returned in the original n-dimensional space by
zero padding the normal.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Real FixedReplay BlockWitness MeasureTheory
open scoped RealInnerProductSpace

variable {d n : ℕ}

def vec (x : Space d) : Vec d := (WithLp.equiv 2 _).symm x

theorem inner_eq (x y : Vec d) : ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [real_inner_comm, PiLp.inner_apply]
  simp [RCLike.inner_apply]

theorem inner_vec (v z : Space d) : ⟪vec v, vec z⟫ = linear v z := by
  rw [inner_eq]
  rfl

theorem single (x : Vec d) (i : Fin d) :
    ⟪EuclideanSpace.single i (1:ℝ),x⟫ = x i := by
  simp [EuclideanSpace.inner_single_left]

theorem decompose (x : Vec d) : ∑ i, (x i) • EuclideanSpace.single i (1:ℝ) = x := by
  apply PiLp.ext
  intro j
  rw [← single (∑ i, (x i) • EuclideanSpace.single i (1:ℝ)) j, inner_sum]
  simp [single,PiLp.smul_apply,EuclideanSpace.single_apply]

def rows (T : Mat d) (x : Vec d) := vec (fun i => ⟪T (EuclideanSpace.single i 1),x⟫)

theorem transposed (T : Mat d) : Transposed (rows T) T := by
  intro b z
  conv_lhs => arg 1; rw [← decompose b]
  rw [map_sum,sum_inner,inner_eq b]
  simp only [map_smul,real_inner_smul_left]
  rfl

def lhs (h : 2*d ≤ n) (i : Fin d) : Fin n := ⟨i,by omega⟩
def rhs (h : 2*d ≤ n) (i : Fin d) : Fin n := ⟨d+i,by omega⟩

def project (h : 2*d ≤ n) (w : Vec n) : Pair (Vec d) :=
  pair (vec (fun i => w (lhs h i))) (vec (fun i => w (rhs h i)))

def inject (h : 2*d ≤ n) (a : Pair (Vec d)) : Vec n :=
  (∑ i, EuclideanSpace.single (lhs h i) (a.1 i)) +
  (∑ i, EuclideanSpace.single (rhs h i) (a.2 i))

theorem pairing (h : 2*d ≤ n) (a : Pair (Vec d)) (w : Vec n) :
    ⟪inject h a,w⟫ = ⟪a,project h w⟫ := by
  rw [inject, inner_add_left, sum_inner, sum_inner, WithLp.prod_inner_apply, inner_eq, inner_eq]
  simp [EuclideanSpace.inner_single_left,project,pair,vec,mul_comm]

theorem project_inject (h : 2*d ≤ n) (a : Pair (Vec d)) : project h (inject h a) = a := by
  have he (i j : Fin d) : lhs h i ≠ rhs h j := by
    simp only [lhs,rhs,ne_eq,Fin.mk.injEq]
    omega
  have hl (i j : Fin d) : lhs h i = lhs h j ↔ i = j := by simp [lhs,Fin.ext_iff]
  have hr (i j : Fin d) : rhs h i = rhs h j ↔ i = j := by simp [rhs,Fin.ext_iff]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply PiLp.ext
    intro i
    change inject h a (lhs h i) = a.1 i
    rw [← single (inject h a) (lhs h i), inject, inner_add_right, inner_sum, inner_sum]
    simp [single,EuclideanSpace.single_apply,he,hl]
  · apply PiLp.ext
    intro i
    change inject h a (rhs h i) = a.2 i
    rw [← single (inject h a) (rhs h i), inject, inner_add_right, inner_sum, inner_sum]
    simp [single,EuclideanSpace.single_apply,fun j => (he j i).symm,hr]

theorem inject_norm (h : 2*d ≤ n) (a : Pair (Vec d)) : ‖inject h a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,pairing,project_inject,real_inner_self_eq_norm_sq]

theorem project_norm (h : 2*d ≤ n) (w : Vec n) : ‖project h w‖ ≤ ‖w‖ := by
  by_cases hz : project h w = 0
  · simp [hz]
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm (inject h (project h w)) w)
  rw [pairing,real_inner_self_eq_norm_sq,inject_norm,sq] at hi
  exact le_of_mul_le_mul_left hi (norm_pos_iff.mpr hz)

theorem project_sub (h : 2*d ≤ n) (x y : Vec n) :
    project h (x-y) = project h x - project h y := rfl

theorem project_padded (h : 2*d ≤ n) (T : Mat d) (z : Space d) :
    project h (padded n T z) = graph (rows T) (vec z) := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply PiLp.ext
    intro i
    change padded n T z (lhs h i) = z i
    simp [padded,lhs]
  · apply PiLp.ext
    intro i
    change padded n T z (rhs h i) = ⟪T (EuclideanSpace.single i 1), vec z⟫
    rw [inner_eq]
    simp [padded,rhs,vec]

def padCut (h : 2*d ≤ n) (c : Cut (Pair (Vec d))) : Cut (Vec n) :=
  ⟨inject h c.a,c.b⟩

theorem reject_iff (h : 2*d ≤ n) (c : Cut (Pair (Vec d))) (w : Vec n) :
    Reject (padCut h c) w ↔ Reject c (project h w) := by
  simp only [Reject,padCut,pairing]

theorem covers {T : Mat d} {z : Space d} {ε : ℝ} {c : Cut (Pair (Vec d))}
    (h : 2*d ≤ n) (hc : Covers c (graph (rows T) (vec z)) ε) :
    Covers (padCut h c) (padded n T z) ε := by
  intro y hy
  change ⟪inject h c.a,y⟫ ≤ c.b
  rw [pairing]
  apply hc
  rw [← project_padded h,← project_sub]
  exact (project_norm h _).trans hy

end Feasibility.Survivors.Trial
