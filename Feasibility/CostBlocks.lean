import Feasibility.Schedule
import Feasibility.Woodbury

/-!
# Block arithmetic for one Woodbury batch

Cost semantics: one product with accumulation on blocks of side at most s,
or one positive square inverse of order s, is charged `rebuild c s`.
These are the fast linear algebra primitives of the model. The rectangular
products below use actual partitions of all three index types. The expression
for the correction reuses the right factor and never multiplies two dense
ambient matrices. Copying, scaling and entrywise arithmetic are billed in
the enclosing job.
-/

noncomputable section
namespace Feasibility.Schedule.Block
open Matrix
open scoped Matrix

variable {m k n : Type*} [Fintype m] [Fintype k] [Fintype n] {s : ℕ}

/-- The last block on each axis may be short. -/
abbrev Axis (m : Type*) [Fintype m] (s : ℕ) :=
  Fin ⌈(Fintype.card m : ℝ) / s⌉₊

def index (hs : 0 < s) (i : m) : Axis m s :=
  ⟨(Fintype.equivFin m i).val / s, by
    apply (Nat.div_lt_iff_lt_mul hs).mpr
    refine lt_of_lt_of_le (Fintype.equivFin m i).isLt ?_
    have he := (div_le_iff₀ (show 0 < (s : ℝ) by positivity)).mp
      (Nat.le_ceil ((Fintype.card m : ℝ) / s))
    exact_mod_cast he⟩

abbrev Group (hs : 0 < s) (a : Axis m s) := {i : m // index hs i = a}

theorem group_size (hs : 0 < s) (a : Axis m s) : Fintype.card (Group hs a) ≤ s := by
  let f : Group hs a → Fin s := fun i =>
    ⟨(Fintype.equivFin m i.val).val % s, Nat.mod_lt _ hs⟩
  have hi : Function.Injective f := by
    intro i j hij
    have hq := congrArg Fin.val (i.property.trans j.property.symm)
    have hr := congrArg Fin.val hij
    change (Fintype.equivFin m i.val).val / s = (Fintype.equivFin m j.val).val / s at hq
    change (Fintype.equivFin m i.val).val % s = (Fintype.equivFin m j.val).val % s at hr
    apply Subtype.ext
    apply (Fintype.equivFin m).injective
    apply Fin.ext
    exact (Nat.mod_add_div _ s).symm.trans (by rw [hq, hr, Nat.mod_add_div])
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

def tile (hs : 0 < s) (A : Matrix m n ℝ) (a : Axis m s) (b : Axis n s) :
    Matrix (Group hs a) (Group hs b) ℝ := Matrix.of fun i j => A i.val j.val

/-- One small matrix product for each triple of blocks. -/
def pieces (hs : 0 < s) (A : Matrix m k ℝ) (B : Matrix k n ℝ)
    (a : Axis m s) (b : Axis k s) (z : Axis n s) :=
  tile hs A a b * tile hs B b z

def assemble (hs : 0 < s) (A : Matrix m k ℝ) (B : Matrix k n ℝ) : Matrix m n ℝ :=
  let P := pieces hs A B
  Matrix.of fun i j => ∑ b, P (index hs i) b (index hs j) ⟨i,rfl⟩ ⟨j,rfl⟩

theorem assemble_eq (hs : 0 < s) (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    assemble hs A B = A * B := by
  ext i j
  exact Fintype.sum_fiberwise (index (m := k) hs) (fun x => A i x * B x j)

structure Charged (α : Type*) where
  value : α
  work : ℝ

def charge (c s m k n : ℝ) := tiles m s * tiles k s * tiles n s * rebuild c s

def product (c : ℝ) (hs : 0 < s) (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    Charged (Matrix m n ℝ) :=
  ⟨assemble hs A B, (Fintype.card (Axis m s × Axis k s × Axis n s) : ℝ) * rebuild c s⟩

theorem product_work (c : ℝ) (hs : 0 < s) (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (product c hs A B).work = charge c s (Fintype.card m) (Fintype.card k) (Fintype.card n) := by
  simp only [product, Axis, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    charge, tiles, mul_assoc]

theorem product_value (c : ℝ) (hs : 0 < s) (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (product c hs A B).value = A * B := assemble_eq hs A B

theorem tiles_self {r : ℝ} (hr : 0 < r) : tiles r r = 1 := by
  simp [tiles, div_self hr.ne']

variable [DecidableEq k]

def invert (c : ℝ) (S : Matrix k k ℝ) : Charged (Matrix k k ℝ) :=
  ⟨S⁻¹, rebuild c (Fintype.card k)⟩

/-- In a deletion use the negative sign inside and the positive sign
outside. For an insertion reverse the signs. No operations for rank zero. -/
def update (c : ℝ) (del : Bool) (P : Matrix m m ℝ) (U : Matrix m k ℝ) :
    Charged (Matrix m m ℝ) :=
  if h : 0 < Fintype.card k then
    let L := product c h P U
    let R := product c h Uᵀ P
    let H := product c h R.value U
    let W := invert c (if del then 1 - H.value else 1 + H.value)
    let E := product c h L.value W.value
    let F := product c h E.value R.value
    ⟨if del then P + F.value else P - F.value,
      L.work + R.work + H.work + W.work + E.work + F.work⟩
  else ⟨P, 0⟩

theorem update_value (c : ℝ) (del : Bool) (P : Matrix m m ℝ) (U : Matrix m k ℝ) :
    (update c del P U).value =
      if del then Woodbury.dropInverse P U else Woodbury.addInverse P U := by
  unfold update
  split
  · cases del <;> simp only [product_value, invert, Woodbury.dropInverse, Woodbury.addInverse,
      Bool.false_eq_true, if_false, if_true, Matrix.mul_assoc]
  · rename_i h
    haveI : IsEmpty k := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    have hz (C : Matrix m k ℝ) : C * Uᵀ = 0 := by
      ext i j
      simp [Matrix.mul_apply]
    simp [Woodbury.dropInverse, Woodbury.addInverse, hz]

/-- Five rectangular products and one inverse. -/
def bill (c d r : ℝ) :=
  charge c r d d r + charge c r r d d + charge c r r d r + rebuild c r +
    charge c r d r r + charge c r d r d

theorem update_work (c : ℝ) (del : Bool) (P : Matrix m m ℝ) (U : Matrix m k ℝ) :
    (update c del P U).work = if Fintype.card k = 0 then 0
      else bill c (Fintype.card m) (Fintype.card k) := by
  unfold update
  split
  · rename_i h
    simp only [if_neg h.ne', product_work, invert, bill]
  · rename_i h
    rw [if_pos (Nat.eq_zero_of_not_pos h)]

theorem bill_bound {c C d r : ℝ} (hc : 0 ≤ c) (hC : 2*c ≤ C) (hr : 0 < r)
    (hle : r ≤ d) : bill c d r ≤ updateCost C d r := by
  rw [updateCost, if_neg hr.ne', if_pos hle]
  unfold bill charge
  rw [tiles_self hr]
  have ht : 0 ≤ tiles d r := by unfold tiles; positivity
  have h : 2 * rebuild c r ≤ rebuild C r := by
    unfold rebuild
    rw [← mul_assoc, ← mul_assoc]
    gcongr
  calc
    _ = (3 * tiles d r ^ 2 + 2 * tiles d r + 1) * rebuild c r := by ring
    _ ≤ (3 * tiles d r ^ 2 + tiles d r + 1) * (2 * rebuild c r) := by
      have hw : 0 ≤ rebuild c r := by unfold rebuild; positivity
      nlinarith only [hw, mul_nonneg (sq_nonneg (tiles d r)) hw]
    _ ≤ _ := by gcongr

theorem update_bound {c C : ℝ} (hc : 0 ≤ c) (hC : 2*c ≤ C)
    (del : Bool) (P : Matrix m m ℝ) (U : Matrix m k ℝ)
    (h : Fintype.card k ≤ Fintype.card m) :
    (update c del P U).work ≤ updateCost C (Fintype.card m) (Fintype.card k) := by
  rw [update_work]
  split
  · rename_i h0
    simp [h0, updateCost]
  · rename_i h0
    exact bill_bound hc hC (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast h)

end Feasibility.Schedule.Block
