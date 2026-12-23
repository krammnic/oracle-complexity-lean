import Feasibility.EfficientLipschitz
import Feasibility.BlockPrecision

/-!
# Scalar arithmetic for guarded objective queries

One gate computes the query norm before any objective access. One shared
normalization scale then serves every coordinate, with a zero test even
when the returned vector vanishes. The running minimum keeps the earlier
record at a tie. Its count is the number of paid calls.
-/
noncomputable section
namespace Feasibility.Efficient.Guard
open Free (V assess best)
open BlockPrecision (Expr)
open Reductions (inward)

variable {d : Type} [Fintype d]

def squares (x : V d) : List d → Expr
  | [] => .word 0
  | i :: is => .add (.mul (.word (x i)) (.word (x i))) (squares x is)

omit [Fintype d] in
theorem squares_eval (x : V d) (l : List d) :
    (squares x l).eval = (l.map fun i => x i ^ 2).sum := by
  induction l with
  | nil => rfl
  | cons i is ih => simp [squares, Expr.eval, ih, sq]

omit [Fintype d] in
theorem squares_cost (x : V d) (l : List d) :
    (squares x l).cost = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons i is ih => simp only [squares, Expr.cost, ih, List.length_cons]; omega

def magnitude (x : V d) := Expr.root (squares x Finset.univ.toList)

theorem magnitude_eval (x : V d) : (magnitude x).eval = ‖x‖ := by
  classical
  have h : (squares x Finset.univ.toList).eval = ‖x‖ ^ 2 := by
    rw [squares_eval, ← List.sum_toFinset _ (Finset.nodup_toList _),
      Finset.toList_toFinset, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [magnitude, Expr.eval, h, Real.sqrt_sq (norm_nonneg _)]

theorem magnitude_cost (x : V d) : (magnitude x).cost = 2*Fintype.card d + 1 := by
  simp [magnitude, Expr.cost, squares_cost]

def scaleExpr (x : V d) := Expr.quotient (.word (-1)) (magnitude x)

def normalize (x : V d) : V d × ℕ :=
  let s := scaleExpr x
  let e := fun i => Expr.mul (.word s.eval) (.word (x i))
  ((WithLp.equiv 2 _).symm (fun i => (e i).eval), s.cost + ∑ i, (e i).cost)

theorem normalize_value (x : V d) : (normalize x).1 = inward x := by
  have h : (scaleExpr x).eval = -‖x‖⁻¹ := by
    simp only [scaleExpr, Expr.eval, magnitude_eval]
    split <;> simp_all [div_eq_mul_inv]
  ext i
  simp [normalize, h, Expr.eval, inward]

theorem normalize_cost (x : V d) :
    (normalize x).2 = 3*Fintype.card d + 3 := by
  simp only [normalize, scaleExpr, Expr.cost, magnitude_cost, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]
  omega

/-- The second output counts the scalar syntax plus one comparison with
D. The value and normal come from the same reply on the inside branch. -/
def gate (F : V d → ℝ × V d) (D : ℝ) (q : V d) : (V d × Option ℝ) × ℕ :=
  let h := magnitude q
  if h.eval ≤ D then
    let a := F q
    let z := normalize a.2
    ((z.1, some a.1), h.cost + 1 + z.2)
  else
    let z := normalize q
    ((z.1, none), h.cost + 1 + z.2)

theorem gate_spec (F : V d → ℝ × V d) (D : ℝ) (q : V d) :
    (gate F D q).1 = assess F D q ∧ (gate F D q).2 = 5*Fintype.card d + 5 := by
  simp only [gate, magnitude_eval, magnitude_cost, assess]
  split <;> simp only [normalize_value, normalize_cost, true_and] <;> omega

theorem outside (F : V d → ℝ × V d) {D : ℝ} {q : V d} (h : D < ‖q‖) :
    (gate F D q).1 = (inward q, none) := by
  rw [(gate_spec F D q).1, assess, if_neg (not_le.mpr h)]

def offset (o x : V d) : V d × ℕ :=
  let e := fun i => Expr.add (.word (o i)) (.word (x i))
  ((WithLp.equiv 2 _).symm (fun i => (e i).eval), ∑ i, (e i).cost)

theorem offset_spec (o x : V d) : (offset o x).1 = o+x ∧ (offset o x).2 = Fintype.card d := by
  refine ⟨rfl, ?_⟩
  simp [offset, Expr.cost]

abbrev Entry (d : Type) [Fintype d] := V d × Option ℝ
abbrev Saved (d : Type) [Fintype d] := Option (V d × ℝ) × ℕ

def keep (x : Saved d) (p : Entry d) : Saved d :=
  match p.2 with
  | none => x
  | some v =>
    let old := x.1
    let m := match old with
      | none => some (p.1,v)
      | some b => if v < b.2 then some (p.1,v) else some b
    (m,x.2+1)

theorem tie {q y : V d} {v : ℝ} (n : ℕ) :
    keep (some (q,v),n) (y,some v) = (some (q,v),n+1) := by
  simp [keep]

def values (L : List (Entry d)) := L.filterMap (fun p => p.2.map (Prod.mk p.1))

theorem keep_spec (L : List (Entry d)) :
    L.foldl keep (none,0) = ((values L).argmin Prod.snd, (values L).length) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L p ih =>
    rw [List.foldl_append, ih]
    rcases p with ⟨q, _ | v⟩
    · simp [keep,values]
    · have he : values (L ++ [(q,some v)]) = values L ++ [(q,v)] := by
        rw [values, List.filterMap_append]
        rfl
      rw [he, List.argmin_concat, List.length_append]
      simp only [List.foldl_cons, List.foldl_nil, keep]
      cases List.argmin Prod.snd (values L) <;> rfl

/-- Reserve one test of each option, one scalar comparison, a counter
increment, and room to copy all coordinates and the new value. -/
def keepCost (x : Saved d) (p : Entry d) : ℕ :=
  match p.2 with
  | none => 1
  | some v => match x.1 with
    | none => 2 + 1 + (Fintype.card d + 1)
    | some b => 2 + 1 + 1 + if v < b.2 then Fintype.card d + 1 else 0

theorem keep_cost (x : Saved d) (p : Entry d) : keepCost x p ≤ Fintype.card d + 5 := by
  unfold keepCost
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- Include the origin shift, domain test, normalization, at most one
zero test per direction coordinate for the controller, and the best-value
update. The oracle's own internal work is excluded. -/
def probeCost (F : V d → ℝ × V d) (D : ℝ) (o x : V d) (s : Saved d) : ℕ :=
  let p := offset o x
  let a := gate F D p.1
  p.2 + a.2 + Fintype.card d + keepCost s (p.1,a.1.2)

theorem per_probe (F : V d → ℝ × V d) (D : ℝ) (o x : V d) (s : Saved d) :
    (gate F D (offset o x).1).1 = assess F D (o+x) ∧
    probeCost F D o x s ≤ 8*Fintype.card d + 10 := by
  refine ⟨by rw [(offset_spec o x).1, (gate_spec F D _).1], ?_⟩
  simp only [probeCost, (offset_spec o x).2, (gate_spec F D _).2]
  have := keep_cost s ((offset o x).1,(gate F D (offset o x).1).1.2)
  omega

variable [DecidableEq d]

/-- Streaming the labels from the actual guarded search gives the same
point and paid count as filtering the list and taking its first argmin. -/
theorem minimize_stream (make : Factory d) (F : V d → ℝ × V d) (D : ℝ)
    (o : V d) (B r : ℝ) :
    let L := search make (assess F D) o B r
    let s := L.foldl keep (none,0)
    ((s.1.getD (0,0)).1,s.2) = minimize make F D o B r := by
  simp only [keep_spec]
  rfl

/-- Every entry of the unfiltered trace, including outside-domain
probes, has the computed label and the same linear work bound for any
incoming saved state. -/
theorem actual_probe (make : Factory d) (F : V d → ℝ × V d) (D : ℝ)
    (o : V d) (B : ℝ) {r : ℝ} (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r)
    (p : Entry d) (hp : p ∈ search make (assess F D) o B r) (s : Saved d) :
    (gate F D (offset o (p.1-o)).1).1 = ((assess F D p.1).1,p.2) ∧
    probeCost F D o (p.1-o) s ≤ 8*Fintype.card d + 10 := by
  obtain ⟨he,hw⟩ := per_probe F D o (p.1-o) s
  rw [add_sub_cancel] at he
  exact ⟨he.trans (congrArg (Prod.mk (assess F D p.1).1)
    ((search_spec (assess F D) o make B hn hr).2.1 p hp).symm),hw⟩

end Feasibility.Efficient.Guard
