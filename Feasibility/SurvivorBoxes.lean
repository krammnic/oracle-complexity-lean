import Feasibility.BlockDepth

/-!
# Bounding boxes for the dissection proof of Brunn–Minkowski

A piece has its own box. Cutting an edge at its midpoint reduces
the sum of the edge lengths by half the length of that edge.
-/

noncomputable section
namespace Feasibility.Survivors.Dissection
open MeasureTheory Real Finset Set

structure Piece (d : ℕ) where
  body : Set (Space d)
  compact : IsCompact body
  lo : Space d
  hi : Space d
  valid : lo ≤ hi
  inside : body ⊆ Set.Icc lo hi

variable {d : ℕ} {ε a b : ℝ} {A B : Piece d} {C : Set (Space d)}

theorem cover {P : Set (Space d)} (hk : IsCompact P) (hv : 0 < volume.real P) :
    ∃ A : Piece d, A.body = P := by
  have hn := nonempty_of_measureReal_ne_zero hv.ne'
  have h (i : Fin d) : ∃ l u : ℝ, l ≤ u ∧ ∀ x ∈ P, l ≤ x i ∧ x i ≤ u := by
    obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hn (continuous_apply i).continuousOn
    obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hn (continuous_apply i).continuousOn
    exact ⟨x i,y i,hmin hy,fun _ hz => ⟨hmin hz,hmax hz⟩⟩
  choose l u hle hbounds using h
  exact ⟨⟨P,hk,l,u,hle,fun x hx => ⟨fun i => (hbounds i x hx).1,
    fun i => (hbounds i x hx).2⟩⟩,rfl⟩

def width (A : Piece d) := ∑ i, (A.hi i - A.lo i)

theorem width_nonneg (A : Piece d) : 0 ≤ width A :=
  sum_nonneg fun i _ => sub_nonneg.mpr (A.valid i)

theorem width_le (A : Piece d) (i : Fin d) : A.hi i - A.lo i ≤ width A :=
  single_le_sum (f := fun j => A.hi j - A.lo j) (fun j _ => sub_nonneg.mpr (A.valid j))
    (mem_univ i)

theorem change_edge (A B : Piece d) (i : Fin d)
    (he : ∀ j, j ≠ i → B.hi j - B.lo j = A.hi j - A.lo j) :
    width B = width A - (A.hi i - A.lo i) + (B.hi i - B.lo i) := by
  unfold width
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => A.hi j - A.lo j) (mem_univ i),
    add_sub_cancel_right]
  exact congrArg (· + _) (sum_congr rfl (fun j hj => he _ (mem_erase.mp hj).1))

/-- The target contains all relevant perturbed convex combinations.
The boxes are needed to keep opposite pieces disjoint. -/
def Holds (ε a b : ℝ) (A B : Piece d) (C : Set (Space d)) :=
  ∀ x ∈ Set.Icc A.lo A.hi, ∀ y ∈ Set.Icc B.lo B.hi,
    (∃ u ∈ A.body, ‖x-u‖ ≤ ε) → (∃ v ∈ B.body, ‖y-v‖ ≤ ε) → a • x + b • y ∈ C

theorem Holds.flip (h : Holds ε a b A B C) : Holds ε b a B A C := by
  intro y hy x hx hv hu
  rw [add_comm]
  exact h x hx y hy hu hv

theorem near_box (hε : 0 ≤ ε) (hs : ∀ i, A.hi i - A.lo i ≤ ε)
    {x : Space d} (hx : x ∈ Set.Icc A.lo A.hi) {u : Space d} (hu : u ∈ A.body) :
    ‖x-u‖ ≤ ε := by
  apply (pi_norm_le_iff_of_nonneg hε).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hx.1 i,hx.2 i,(A.inside hu).1 i,(A.inside hu).2 i,hs i]

theorem scale_mass {q x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (q*x)^a * (q*y)^b = q * (x^a * y^b) := by
  rw [Real.mul_rpow hq hx,Real.mul_rpow hq hy,
    mul_mul_mul_comm, ← Real.rpow_add_of_nonneg hq ha hb,hab, Real.rpow_one]

def Claim (d : ℕ) (ε : ℝ) (k : ℕ) :=
  ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 → ∀ (A B : Piece d) (C : Set (Space d)),
    width A + width B ≤ k*(ε/2) → IsCompact C → Holds ε a b A B C →
    0 < volume.real A.body → 0 < volume.real B.body →
    volume.real A.body ^ a * volume.real B.body ^ b ≤ volume.real C

theorem Claim.scaled {k : ℕ} (ih : Claim d ε k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    {q x y : ℝ} (hq : 0 ≤ q) (hx : 0 < x) (hy : 0 < y)
    (hA : volume.real A.body = q*x) (hB : volume.real B.body = q*y)
    (hw : width A + width B ≤ k*(ε/2)) (hk : IsCompact C) (hs : Holds ε a b A B C) :
    q * (x^a * y^b) ≤ volume.real C := by
  rcases hq.eq_or_lt with h|h
  · rw [← h,zero_mul]; exact measureReal_nonneg
  have h' := ih a b ha hb hab A B C hw hk hs
    (hA.symm ▸ mul_pos h hx) (hB.symm ▸ mul_pos h hy)
  rwa [hA,hB,scale_mass ha hb hab hq hx.le hy.le] at h'

end Feasibility.Survivors.Dissection
