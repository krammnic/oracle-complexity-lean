import Feasibility.Schedule
import Feasibility.Woodbury

/-!
# From scheduled identifiers to explicit inverses

A row identifier indexes one immutable vector throughout its lifetime. We
partition the parent and child into a common, unmodified Gram matrix and two
disjoint batches. A refreshed row appears at its old weight in one batch and
at its new weight in the other. The batch dimensions are exactly the widths
charged by the schedule.
-/

noncomputable section
namespace Feasibility.Schedule.Trace
open Finset Matrix
open scoped Matrix
open Feasibility.Woodbury

variable {D : ℝ} (T : Trace D) {d : Type*}

def rows (B : ℕ → d → ℝ) (I : Finset ℕ) : Matrix I d ℝ :=
  Matrix.of fun i => B i.val

def weights (I : Finset ℕ) (u : ℕ → ℝ) (i : I) := Real.exp (u i.val)

theorem weights_nonneg (I : Finset ℕ) (u : ℕ → ℝ) (i : I) : 0 ≤ weights I u i :=
  (Real.exp_pos _).le

def gram (A : Matrix d d ℝ) (B : ℕ → d → ℝ) (I : Finset ℕ) (u : ℕ → ℝ) :=
  weightedGram A (rows B I) (weights I u)

theorem gram_apply (A : Matrix d d ℝ) (B : ℕ → d → ℝ) (I : Finset ℕ) (u : ℕ → ℝ)
    (i j : d) :
    gram A B I u i j = A i j + ∑ k ∈ I, B k i * Real.exp (u k) * B k j := by
  rw [gram, weightedGram, Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, rows, Matrix.of_apply, weights]
  exact congrArg (A i j + ·) (sum_attach I (fun k => B k i * Real.exp (u k) * B k j))

theorem gram_empty (A : Matrix d d ℝ) (B : ℕ → d → ℝ) (u : ℕ → ℝ) :
    gram A B ∅ u = A := by
  ext i j
  simp [gram_apply]

theorem gram_split (A : Matrix d d ℝ) (B : ℕ → d → ℝ) {K I : Finset ℕ}
    {u v : ℕ → ℝ} (hK : K ⊆ I) (h : ∀ i ∈ K, u i = v i) :
    gram A B I u = gram (gram A B K v) B (I \ K) u := by
  ext i j
  rw [gram_apply, gram_apply, gram_apply, add_assoc]
  congr 1
  have hs := sum_sdiff hK (f := fun k => B k i * Real.exp (u k) * B k j)
  rw [← hs, add_comm]
  exact congrArg (· + _) (sum_congr rfl fun k hk => by simp only [h k hk])

def kept (r j t : ℕ) :=
  (T.job r j t).persistent \ (T.job r j t).changed j

def oldRows (r j t : ℕ) :=
  T.active (parent t (2^j)) \ T.kept r j t

def newRows (r j t : ℕ) :=
  T.active t \ T.kept r j t

theorem kept_sub (r j t : ℕ) :
    T.kept r j t ⊆ T.active (parent t (2^j)) ∩ T.active t := sdiff_subset

private theorem diff_card {I K L : Finset ℕ} (hK : K ⊆ I) (hL : L ⊆ K) :
    (I \ (K \ L)).card = (I \ K).card + L.card := by
  rw [card_sdiff (sdiff_subset.trans hK), card_sdiff hK,
    card_sdiff hL]
  have := card_le_card hK
  have := card_le_card hL
  omega

theorem oldRows_card (r j t : ℕ) : (T.oldRows r j t).card = T.removed r j t := by
  have hK : (T.job r j t).persistent ⊆ T.active (parent t (2^j)) := inter_subset_left
  have hL : (T.job r j t).changed j ⊆ (T.job r j t).persistent := filter_subset _ _
  have h : T.active (parent t (2^j)) \ (T.job r j t).persistent =
      T.active (parent t (2^j)) \ T.active t := by
    ext i
    simp [job]
  rw [oldRows, kept, diff_card hK hL, h, removed]

theorem newRows_card (r j t : ℕ) : (T.newRows r j t).card = T.inserted r j t := by
  have hK : (T.job r j t).persistent ⊆ T.active t := inter_subset_right
  have hL : (T.job r j t).changed j ⊆ (T.job r j t).persistent := filter_subset _ _
  have h : T.active t \ (T.job r j t).persistent =
      T.active t \ T.active (parent t (2^j)) := by
    ext i
    simp [job]
  rw [newRows, kept, diff_card hK hL, h, inserted]

variable (A : Matrix d d ℝ) (B : ℕ → d → ℝ)

/-- The matrix represented by a scheduled record. -/
def snapshot (r j t : ℕ) := gram A B (T.active t) (T.estimate r j t)

def common (r j t : ℕ) := gram A B (T.kept r j t) (T.job r j t).inherited

def obsolete (r j t : ℕ) :=
  Woodbury.batch (rows B (T.oldRows r j t)) (weights _ (T.job r j t).inherited)

def fresh (r j t : ℕ) :=
  Woodbury.batch (rows B (T.newRows r j t)) (weights _ (T.estimate (r+1) j t))

theorem parent_split (r j t : ℕ) :
    T.snapshot A B r (j+1) (parent t (2^j)) =
      T.common A B r j t + T.obsolete B r j t * (T.obsolete B r j t)ᵀ := by
  unfold obsolete
  rw [batch_gram _ _ (weights_nonneg _ _)]
  exact gram_split A B ((T.kept_sub r j t).trans inter_subset_left) (fun _ _ => rfl)

theorem child_split (r j t : ℕ) :
    T.snapshot A B (r+1) j t = T.common A B r j t + T.fresh B r j t * (T.fresh B r j t)ᵀ := by
  unfold fresh
  rw [batch_gram _ _ (weights_nonneg _ _)]
  exact gram_split A B ((T.kept_sub r j t).trans inter_subset_right)
    (fun i hi => T.retained r j t i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)

variable [Fintype d]

theorem gram_pos {A : Matrix d d ℝ} (hA : Positive A) (I : Finset ℕ) (u : ℕ → ℝ) :
    Positive (gram A B I u) :=
  weightedGram_positive hA _ (fun _ => (Real.exp_pos _).le)

theorem gram_form (t : ℕ) (u : ℕ → ℝ) (x : d → ℝ) :
    x ⬝ᵥ gram A B (T.active t) u *ᵥ x =
      T.form t u (x ⬝ᵥ A *ᵥ x) (fun i => B i ⬝ᵥ x) := by
  rw [gram, weightedGram_form]
  exact congrArg (x ⬝ᵥ A *ᵥ x + ·) (sum_attach (T.active t)
    (fun i => Real.exp (u i) * (B i ⬝ᵥ x)^2))

theorem snapshot_bound {A : Matrix d d ℝ} (hA : Positive A) (J t : ℕ) (x : d → ℝ) :
    (x ⬝ᵥ gram A B (T.active t) (T.u t) *ᵥ x) / 2 ≤ x ⬝ᵥ T.snapshot A B J 0 t *ᵥ x ∧
    x ⬝ᵥ T.snapshot A B J 0 t *ᵥ x ≤ 2 * (x ⬝ᵥ gram A B (T.active t) (T.u t) *ᵥ x) := by
  rw [snapshot, T.gram_form, T.gram_form]
  exact T.spectral J t (hA.nonneg x) _

variable [DecidableEq d]

omit [Fintype d] [DecidableEq d] in
theorem snapshot_zero (r j : ℕ) : T.snapshot A B r j 0 = A := by
  rw [snapshot, T.empty, gram_empty]

/-- Both inner systems are strictly positive, including during a refresh. -/
theorem inner_positive {A : Matrix d d ℝ} (hA : Positive A) (r j t : ℕ) :
    Positive (1 - (T.obsolete B r j t)ᵀ *
      (T.snapshot A B r (j+1) (parent t (2^j)))⁻¹ * T.obsolete B r j t) ∧
    Positive (1 + (T.fresh B r j t)ᵀ * (T.common A B r j t)⁻¹ * T.fresh B r j t) := by
  have hc : Positive (T.common A B r j t) := gram_pos B hA _ _
  rw [T.parent_split]
  exact ⟨inner_remove _ (hc.add_batch _) (by rwa [add_sub_cancel_right]), inner_add hc _⟩

/-- Two successive inverse updates using the completed parent. -/
theorem replace_snapshot {A : Matrix d d ℝ} (hA : Positive A) (r j t : ℕ) :
    addInverse (dropInverse (T.snapshot A B r (j+1) (parent t (2^j)))⁻¹ (T.obsolete B r j t))
        (T.fresh B r j t) = (T.snapshot A B (r+1) j t)⁻¹ := by
  have hc : Positive (T.common A B r j t) := gram_pos B hA _ _
  rw [T.parent_split, T.child_split]
  unfold obsolete fresh
  rw [batch_gram _ _ (weights_nonneg _ _), batch_gram _ _ (weights_nonneg _ _)]
  exact replace_rows hc _ _ (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

end Feasibility.Schedule.Trace
