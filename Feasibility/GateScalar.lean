import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Regular equations for individual semialgebraic scalar gates

Write each graph test as a polynomial in its last variable with
multivariate polynomial coefficients in the inputs. The gate can be
partial. A truth table on sign conditions is enough for arbitrary
Boolean combinations of polynomial tests. No simplicity or regularity
is assumed for the defining equations.
-/

noncomputable section
namespace Feasibility.Gate
open Polynomial Filter Topology

abbrev Test (σ : Type) := Polynomial (MvPolynomial σ ℝ)
def atInput {σ : Type} (p : Test σ) (x : σ → ℝ) := p.map (MvPolynomial.eval x)

def sign (y : ℝ) : Fin 3 :=
  if y < 0 then 0 else if 0 < y then 2 else 1

theorem sign_const {p : ℝ[X]} {z : ℝ} (h : p.eval z ≠ 0 ∨ p = 0) :
    ∀ᶠ y in 𝓝 z, sign (p.eval y) = sign (p.eval z) := by
  rcases h with h | rfl
  · have hc : Continuous (fun y : ℝ => p.eval y) := p.differentiable.continuous
    rcases lt_or_gt_of_ne h with hn | hp
    · filter_upwards [hc.continuousAt.eventually_lt (continuousAt_const (y := 0)) hn] with y hy
      change p.eval y < 0 at hy
      simp [sign, hn, hy]
    · filter_upwards [(continuousAt_const (y := 0)).eventually_lt hc.continuousAt hp] with y hy
      change 0 < p.eval y at hy
      simp [sign, not_lt.mpr hp.le, hp, not_lt.mpr hy.le, hy]
  · simp

/-- A singleton Boolean sign fiber must be pinned by a nontrivial polynomial. -/
theorem isolated {ι : Type} [Finite ι] (p : ι → ℝ[X]) (z : ℝ)
    (h : ∀ y, (∀ i, sign ((p i).eval y) = sign ((p i).eval z)) → y = z) :
    ∃ i, (p i).eval z = 0 ∧ p i ≠ 0 := by
  by_contra! hall
  have he : ∀ᶠ y in 𝓝 z, ∀ i, sign ((p i).eval y) = sign ((p i).eval z) := by
    apply eventually_all.mpr
    exact fun i => sign_const (or_iff_not_imp_left.mpr (fun hi => hall i (not_not.mp hi)))
  have hne : ∀ᶠ y in 𝓝[≠] z, y ≠ z := self_mem_nhdsWithin
  obtain ⟨y, hy, hz⟩ := ((he.filter_mono nhdsWithin_le_nhds).and hne).exists
  exact hz (h y hy)

/-- At a multiple root, the derivative just before the first nonvanishing
derivative is a simple defining equation. -/
theorem simple {p : ℝ[X]} {z : ℝ} (hp : p ≠ 0) (hz : p.eval z = 0) :
    ∃ j < p.natDegree, (derivative^[j] p).eval z = 0 ∧
      (derivative (derivative^[j] p)).eval z ≠ 0 := by
  have hD : p.natDegree ≠ 0 := by
    intro h
    have he := eq_C_of_natDegree_eq_zero h
    have hc : p.coeff 0 = 0 := by
      have ht := congrArg (Polynomial.eval z) he
      simpa [hz] using ht.symm
    exact hp (he.trans (by rw [hc, map_zero]))
  by_cases hd : p.derivative.eval z = 0
  · have hl := natDegree_derivative_lt hD
    have hn : p.derivative ≠ 0 := fun h => hD (natDegree_eq_zero_of_derivative_eq_zero h)
    obtain ⟨j,hj,h1,h2⟩ := simple hn hd
    exact ⟨j+1, by omega, h1,h2⟩
  · exact ⟨0,Nat.pos_of_ne_zero hD,hz,hd⟩
termination_by p.natDegree

variable {σ τ : Type} {m D : ℕ}

/-- A bound on the *total* degree, including the output variable. -/
def Degree (p : Test σ) (D : ℕ) :=
  p.natDegree ≤ D ∧ ∀ k, (p.coeff k).totalDegree ≤ D-k

theorem Degree.iterate {p : Test σ} (hp : Degree p D) (k : ℕ) :
    Degree (derivative^[k] p) (D-k) := by
  constructor
  · exact (natDegree_iterate_derivative p k).trans (Nat.sub_le_sub_right hp.1 _)
  intro j
  rw [coeff_iterate_derivative, Nat.sub_sub, Nat.add_comm k j]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (hp.2 _)

/-- Replace the input slots and the output slot by coordinate wires.
Repeated input wires are permitted. -/
def wire (a : σ → τ) (b : τ) (p : Test σ) : MvPolynomial τ ℝ :=
  ∑ k ∈ p.support, MvPolynomial.rename a (p.coeff k) * MvPolynomial.X b ^ k

theorem wire_eval (a : σ → τ) (b : τ) (p : Test σ) (x : τ → ℝ) :
    MvPolynomial.eval x (wire a b p) = (atInput p (x ∘ a)).eval (x b) := by
  simp [wire, atInput, ← eval₂_eq_eval_map, eval₂_eq_sum, Polynomial.sum,
    MvPolynomial.eval_rename]

theorem Degree.wire_le {p : Test σ} (hp : Degree p D) (a : σ → τ) (b : τ) :
    (wire a b p).totalDegree ≤ D := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  have hk' := (le_natDegree_of_mem_supp k hk).trans hp.1
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact (Nat.add_le_add_right ((MvPolynomial.totalDegree_rename_le a _).trans (hp.2 k)) k).trans
    (Nat.sub_add_cancel hk').le

structure Graph (σ : Type) (m D : ℕ) where
  tests : Fin m → Test σ
  bounded : ∀ i, Degree (tests i) D
  accepts : (Fin m → Fin 3) → Prop
  unique : ∀ x z y, accepts (fun i => sign ((atInput (tests i) x).eval z)) →
    accepts (fun i => sign ((atInput (tests i) x).eval y)) → y = z

abbrev Code (m D : ℕ) := Fin m × Fin D × Bool × (Fin m → Fin 3)

theorem code_card (m D : ℕ) :
    Fintype.card (Code m D) = m * (D * (2 * 3^m)) := by
  simp [Code, Fintype.card_fun]

def Graph.eqn (G : Graph σ m D) (q : Code m D) : Test σ :=
  derivative^[q.2.1.val] (G.tests q.1)

def orientation (b : Bool) (y : ℝ) : Prop := if b then 0 < y else y < 0

def Graph.Valid (G : Graph σ m D) (x : σ → ℝ) (z : ℝ) :=
  G.accepts (fun i => sign ((atInput (G.tests i) x).eval z))

def Graph.Certifies (G : Graph σ m D) (q : Code m D) (x : σ → ℝ) (z : ℝ) :=
  G.accepts q.2.2.2 ∧
  (∀ i, sign ((atInput (G.tests i) x).eval z) = q.2.2.2 i) ∧
  (atInput (G.eqn q) x).eval z = 0 ∧
  orientation q.2.2.1 ((atInput (G.eqn q) x).derivative.eval z)

theorem Graph.degree (G : Graph σ m D) (q : Code m D) :
    Degree (G.eqn q) (D-q.2.1.val) := (G.bounded q.1).iterate _

theorem Graph.Certifies.regular {G : Graph σ m D} {q : Code m D} {x : σ → ℝ}
    {z : ℝ} (h : G.Certifies q x z) :
    (atInput (G.eqn q) x).derivative.eval z ≠ 0 := by
  have hs := h.2.2.2
  unfold orientation at hs
  split at hs
  · exact ne_of_gt hs
  · exact ne_of_lt hs

/-- A finite refinement of every accepted sign pattern by the equation,
its derivative order and the orientation of a nonzero diagonal partial. -/
theorem Graph.lift (G : Graph σ m D) (x : σ → ℝ) (z : ℝ) (h : G.Valid x z) :
    ∃ q : Code m D, G.Certifies q x z := by
  let p := fun i => atInput (G.tests i) x
  have hs : ∀ y, (∀ i, sign ((p i).eval y) = sign ((p i).eval z)) → y = z := by
    intro y hy
    apply G.unique x z y h
    change G.accepts (fun i => sign ((p i).eval y))
    rw [funext hy]
    exact h
  obtain ⟨i,hi,hp⟩ := isolated p z hs
  obtain ⟨j,hj,hz,hd⟩ := simple hp hi
  have hj' : j < D := hj.trans_le (natDegree_map_le.trans (G.bounded i).1)
  have he : derivative^[j] (p i) = atInput (derivative^[j] (G.tests i)) x :=
    iterate_derivative_map _ _ _
  rw [he] at hz hd
  let q : Code m D := (i, ⟨j,hj'⟩, decide (0 < ((atInput (derivative^[j] (G.tests i)) x).derivative.eval z)),
    fun l => sign ((p l).eval z))
  refine ⟨q,h,fun _ => rfl,hz,?_⟩
  simp only [q, Graph.eqn, orientation, decide_eq_true_eq]
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) hd

end Feasibility.Gate
