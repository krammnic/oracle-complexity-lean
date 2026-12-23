import Feasibility.EfficientSmooth
import Feasibility.BlockPrecision

/-!
# Scalar evaluation of the accelerated branch

One step uses four shared real coefficients and three vectors of
scalar expressions. Its cost includes zero tests on the quotients.
Restart lengths are public parameters, outside the per-step charge.
-/

noncomputable section
namespace Feasibility.Efficient.Lift
open Reductions Edits.Controller Profile
open Free (V Access)
open Free.Lift (oracle Can)
open BlockPrecision (Expr)
open BlockPrecision.Expr

variable {d : Type} [Fintype d]

namespace Fast

theorem div_eval (x y : Expr) : (quotient x y).eval = x.eval / y.eval := by
  rw [eval]
  split <;> simp_all

def wt (L : ℝ) (i : ℕ) := quotient (mul (word i) (word i)) (mul (word 4) (word L))
def inc (L : ℝ) (i : ℕ) :=
  quotient (add (mul (word 2) (word i)) (word 1)) (mul (word 4) (word L))
def reciprocal (x : ℝ) := quotient (word 1) (word x)
def sumInv (a b : ℝ) := quotient (word 1) (add (word a) (word b))
def blend (a b r x y : ℝ) :=
  mul (word r) (add (mul (word a) (word x)) (mul (word b) (word y)))
def takeStep (x s g : ℝ) := sub (word x) (mul (word s) (word g))

def vector (e : d → Expr) : V d := Free.unpack (fun i => (e i).eval)

def iteration (G : V d → V d) (L : ℝ) (i : ℕ) (x y : V d) : (V d × V d) × ℕ :=
  let a := wt L i
  let b := inc L i
  let r := sumInv a.eval b.eval
  let s := reciprocal L
  let z := fun j => blend a.eval b.eval r.eval (x j) (y j)
  let q := vector z
  let g := G q
  let u := fun j => takeStep (q j) s.eval (g j)
  let v := fun j => takeStep (y j) b.eval (g j)
  ((vector u,vector v),a.cost+b.cost+r.cost+s.cost+∑ j, ((z j).cost+(u j).cost+(v j).cost))

def price (d : Type) [Fintype d] := 14 + Fintype.card d * 8

theorem iteration_cost (G : V d → V d) (L : ℝ) (i : ℕ) (x y : V d) :
    (iteration G L i x y).2 = price d := by
  simp [iteration,wt,inc,sumInv,reciprocal,blend,takeStep,Expr.cost,price]

theorem iteration_value (G : V d → V d) (L : ℝ) (i : ℕ) (x y : V d) :
    let a := Acceleration.weight L i
    let b := Acceleration.increment L i
    let q := Acceleration.mix a b x y
    (iteration G L i x y).1 = (q-L⁻¹ • G q, y-b • G q) := by
  have ha : (wt L i).eval = Acceleration.weight L i := by
    simp [wt,div_eval,eval,Acceleration.weight,sq]
  have hb : (inc L i).eval = Acceleration.increment L i := by
    simp [inc,div_eval,eval,Acceleration.increment]
  have he (a b : ℝ) :
      vector (fun j => blend a b (sumInv a b).eval (x j) (y j)) = Acceleration.mix a b x y := by
    ext j
    change (blend a b _ (x j) (y j)).eval = _
    simp [blend,sumInv,div_eval,eval,Acceleration.mix,one_div]
  have hu (u v : V d) (a : ℝ) :
      vector (fun j => takeStep (u j) a (v j)) = u - a • v := by
    ext j
    change (takeStep (u j) a (v j)).eval = _
    simp [takeStep,eval]
  simp only [iteration,ha,hb,he,hu,reciprocal,div_eval,eval,one_div]

def execute (G : V d → V d) (L : ℝ) (o : V d) : ℕ → (V d × V d) × ℕ
  | 0 => ((o,o),0)
  | i+1 =>
    let p := execute G L o i
    let q := iteration G L i p.1.1 p.1.2
    (q.1,p.2+q.2)

theorem executed (G : V d → V d) (L : ℝ) (o : V d) (k : ℕ) :
    execute G L o k = (Acceleration.run G L o k, k * price d) := by
  induction k with
  | zero => simp [execute,Acceleration.run]
  | succ k ih => simp only [execute,ih,iteration_value,iteration_cost,Acceleration.run,Nat.succ_mul]

def restart (G : V d → V d) (L q : ℝ) (o : V d) : ℕ → V d × ℕ
  | 0 => (o,0)
  | k+1 =>
    let p := restart G L q o k
    let r := execute G L p.1 (Iteration.budget (4*q))
    (r.1.1,p.2+r.2)

theorem restarted (G : V d → V d) (L q : ℝ) (o : V d) (k : ℕ) :
    restart G L q o k = (Acceleration.repeatBlocks G L q o k,
      k * Iteration.budget (4*q) * price d) := by
  induction k with
  | zero => simp [restart,Acceleration.repeatBlocks]
  | succ k ih => simp only [restart,ih,executed,Acceleration.repeatBlocks,Nat.succ_mul,Nat.add_mul]

def program (G : V d → V d) (L μ D δ : ℝ) (o : V d) :=
  let q := Real.sqrt (L/μ)
  let K := D*Real.sqrt (L/δ)
  if K ≤ q then
    let p := execute G L o (Iteration.budget (2*K))
    (p.1.1,p.2)
  else restart G L q o (Iteration.budget (Real.log (K/q)/Real.log 2))

theorem program_cost (G : V d → V d) (L μ D δ : ℝ) (o : V d) :
    let p := Acceleration.solve G L μ D δ o
    program G L μ D δ o = (p.1,p.2 * price d) := by
  simp only [program,Acceleration.solve]
  split
  · rw [executed]
  · rw [restarted]

theorem price_le (hd : 0 < Fintype.card d) :
    price d ≤ 22 * (Fintype.card d)^2 := by
  unfold price
  nlinarith [Nat.mul_le_mul_left (Fintype.card d) hd]

end Fast

variable [DecidableEq d] {D r R L μ δ a : ℝ} {x : V d} {f : V d → ℝ} {G : V d → V d}

/-- The accelerated computation is used in the small condition-number
regime. Otherwise the return value and its budget use the lifted tape. -/
theorem scheduled_strong_smooth (hf : ∀ z, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hc : ConvexOn ℝ Set.univ (fun z => f z - μ / 2 * ‖z‖^2))
    (hg : ∀ z y, ‖G z - G y‖ ≤ L*‖z-y‖)
    (hd : 0 < Fintype.card d) (hL : 0 < L) (hμ : 0 < μ)
    (hr : 1 ≤ L/μ) (hδ : 0 < δ)
    (hmin : ∀ z, f x ≤ f z) (o : V d) (hD : ‖o-x‖ ≤ D) (ha : 0 ≤ a) :
    let p := strong (oracle f G) o D L μ δ
    let b := min (Fintype.card d:ℝ) (Real.sqrt (L/μ))
    Can d (fun O => strong O o D L μ δ) ∧
    f p.1 - f x ≤ δ ∧ (p.2:ℝ) ≤ (factor+1)*(1+cost b (D*Real.sqrt (L/δ))) ∧
    (if Real.sqrt (L/μ) ≤ Fintype.card d then
      Fast.program G L μ D δ o = (p.1,p.2 * Fast.price d) ∧
      Fast.price d ≤ 22 * (Fintype.card d)^2
    else Work (oracle f G) o D L δ a) := by
  obtain ⟨hv,hq⟩ := strong_smooth hf hc hg (by exact_mod_cast hd) hL hμ hr hδ hmin o hD
  refine ⟨strong_access _ _ _ _ _,hv,hq,?_⟩
  dsimp only [strong]
  split
  · exact ⟨Fast.program_cost G _ _ _ _ _,Fast.price_le hd⟩
  · exact paid _ _ _ _ _ ha

end Feasibility.Efficient.Lift

namespace Feasibility.Efficient
open Edits.Controller
open Free (V Access)

theorem scheduled_box {n : ℕ} {R r a : ℝ} {S : Set (V (Fin n))} {O : V (Fin n) → Option (V (Fin n))}
    (hn : 0 < n) (hr : 0 < r) (hR : r ≤ R) (ha : 0 ≤ a)
    (hO : Free.valid S O) (hbox : ∀ u ∈ S, Separation.Box.inside R u) :
    let hd : 0 < Fintype.card (Fin n) := by simpa using hn
    let D := Reductions.Box.radius n R r
    let p := decideBall (scheduled (levels hd)) O 0 D r
    Access (fun _ : V (Fin n) => True) (fun H => decideBall (scheduled (levels hd)) H 0 D r) ∧
    SearchBudget (Free.reply O) 0 hd D r a (ridge_pos D hr) ∧
    ((∃ u, p.1 = some u ∧ u ∈ S) ∨
      (p.1 = none ∧ ¬ ∃ z, ∀ u, ‖u-z‖ ≤ r → u ∈ S)) ∧
    (p.2 : ℝ) ≤ factor*(1+n*Real.log (1+((R-r)/r)^2)) := by
  have hd : 0 < Fintype.card (Fin n) := by simpa using hn
  exact ⟨separation_access _ _ _ _,search_budget _ _ hd ha _ hr,box _ hn hr hR hO hbox⟩

end Feasibility.Efficient
