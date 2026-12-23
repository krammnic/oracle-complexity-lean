import Feasibility.FreeInsert

/-! # A finite adaptive search with no arithmetic budget
The rule for picking a point depends only on the current rows and public
parameters. Only F is accessed as an oracle. The labels can record
membership, values, and the difference between oracle and domain cuts. -/
noncomputable section
namespace Feasibility.Free
open Determinant Endpoint Edits Matrix Reductions Profile
open scoped Matrix RealInnerProductSpace ComplexOrder
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
abbrev V (d : Type) := EuclideanSpace ℝ d

def C : ℝ := 100000000000
theorem Cpos : 1 ≤ C := by norm_num [C]
theorem gain_eq : gain = 10 / C := by norm_num [gain,C]

def budget (n v : ℝ) : ℕ := ⌈100*C/gain*(1+cost n v)⌉₊
theorem budget_ge (n v : ℝ) : 100*C/gain*(1+cost n v) ≤ (budget n v : ℝ) := Nat.le_ceil _
theorem budget_le {n v : ℝ} (hn : 0 < n) (hv : 0 ≤ v) :
    (budget n v : ℝ) ≤ (100*C/gain+1)*(1+cost n v) := by
  have hc : 0 ≤ cost n v := (show (0:ℝ) ≤ n*v/(n+v) by positivity).trans (sandwich hn hv).1
  have h := Nat.ceil_lt_add_one (show 0 ≤ 100*C/gain*(1+cost n v) by
    unfold C gain; positivity)
  unfold budget
  linarith

namespace Data
variable (P : Data d ι)

def live (B : ℝ) := (∃ x, P.ok x) ∧ ∀ y, P.ok y → B ≤ P.value y

open Classical in
def pick := if h : ∃ x, P.good x then Classical.choose h else 0

theorem picked {B : ℝ} (hb : P.live B) : P.good P.pick := by
  have h := P.exists_good hb.2 hb.1
  unfold pick
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem advanced {B : ℝ} (hb : P.live B) (a : d → ℝ) (ha : a ≠ 0) :
    (P.insert P.pick a ha).live (B+gain) := by
  have hx := P.picked hb
  exact ⟨⟨_,P.inserted_ok P.pick a ha hx.1⟩,
    fun y hy => (add_le_add_right (hb.2 _ hx.1) _).trans (P.insert_gain _ _ _ ha hx hy)⟩

end Data

def empty (l v : d → ℝ) (H U A : ℝ) (hl : ∀ i, 0 < l i) (hU : 0 < U) (hA : 0 ≤ A) :
    Data d Empty where
  l := l
  M := 0
  b := 0
  ρ := 0
  H := H
  U := U
  A := A
  v := v
  hl := hl
  hρ := fun i => i.elim
  hU := hU
  hA := hA

theorem empty_value (l v : d → ℝ) (H U A : ℝ) (hl : ∀ i, 0 < l i) (hU : 0 < U)
    (hA : 0 ≤ A) (y : d → ℝ) :
    (empty l v H U A hl hU hA).value y = ridgeSq l y/2 + cap U A (H+v ⬝ᵥ y) := by
  let B := slackRows (empty l v H U A hl hU hA).M ((empty l v H U A hl hU hA).s y)
  have he : Bᵀ*B = 0 := by ext i j; simp [Matrix.mul_apply]
  have hv : volume l B = 0 := by
    rw [volume,gram,he,add_zero,div_self (PosDef.diagonal hl).det_pos.ne',Real.log_one,zero_div]
  rw [Data.value,barrier]
  erw [hv]
  simp [Data.h,empty]

variable {Y : Type*}

def unpack (u : d → ℝ) : V d := (EuclideanSpace.equiv d ℝ).symm u

omit [DecidableEq d] in
theorem dot (a : V d) (v : d → ℝ) :
    (⇑a) ⬝ᵥ v = ⟪a,unpack v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]; rfl

/- At each step take a single reply. A zero direction ends the search. -/
open Classical in
def search (F : V d → V d × Y) (o : V d) : ℕ → {ι : Type} → [Fintype ι] →
    Data d ι → List (V d × Y)
  | 0, _, _, _ => []
  | k+1, _, _, P =>
    let q := o + unpack P.pick
    let a := F q
    (q,a.2) :: (if h : (⇑a.1) = 0 then []
      else search F o k (P.insert P.pick (⇑a.1) h))

variable (F : V d → V d × Y) (o : V d)

theorem length (k : ℕ) (P : Data d ι) : (search F o k P).length ≤ k := by
  induction k generalizing ι with
  | zero => simp [search]
  | succ k ih =>
    rw [search,List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact Nat.zero_le _
    · apply ih

def init (l : ℝ) (hl : 0 < l) : Data d Empty :=
  empty (fun _ => l) 0 1 1 0 (fun _ => hl) one_pos le_rfl

theorem init_live {l : ℝ} (hl : 0 < l) : (init (d:=d) l hl).live 0 := by
  constructor
  · exact ⟨0,fun i => i.elim,by simp [init,empty,Data.h]⟩
  intro y _
  rw [init,empty_value]
  simp only [zero_dotProduct,add_zero,cap,div_one,Real.log_one]
  have hr : 0 ≤ ridgeSq (fun _ => l) y := Finset.sum_nonneg fun _ _ =>
    mul_nonneg hl.le (sq_nonneg _)
  linarith

end Feasibility.Free
