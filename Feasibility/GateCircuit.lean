import Feasibility.GateScalar
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Triangular lifts of bounded-arity circuits

Fix the routing and operation names on a discrete path. The external
wires include the variable input and any scalar parameters. Each gate
may use only external wires and earlier outputs. All local equations
and guard polynomials are in these same coordinates, with no growth
in their degree as circuit depth increases.
-/
noncomputable section
namespace Feasibility.Gate

abbrev Circuit (σ ι : Type) (n a : ℕ) := Fin n → ι × (Fin a → σ ⊕ Fin n)

theorem description_count (σ ι : Type) [Fintype σ] [Fintype ι] (n a m D : ℕ) :
    Fintype.card (Circuit σ ι n a × (Fin n → Code m D)) =
      (Fintype.card ι * (Fintype.card σ + n)^a * (m * (D * (2 * 3^m))))^n := by
  simp only [Circuit, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_sum, code_card, mul_pow, Fintype.card_bool]

namespace Circuit
variable {σ ι : Type} {a n m D : ℕ}
  (C : Circuit σ ι n a) (L : ι → Graph (Fin a) m D)

def Earlier := ∀ i l j, (C i).2 l = Sum.inr j → j < i

def args (x : σ → ℝ) (y : Fin n → ℝ) (i : Fin n) :=
  (Sum.elim x y) ∘ (C i).2

def Run (x : σ → ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ i, (L (C i).1).Valid (args C x y i) (y i)

def Cert (q : Fin n → Code m D) (x : σ → ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ i, (L (C i).1).Certifies (q i) (args C x y i) (y i)

def eqn (q : Fin n → Code m D) (i : Fin n) :=
  wire (C i).2 (Sum.inr i) ((L (C i).1).eqn (q i))

def equations (q : Fin n → Code m D) (x : σ → ℝ) (y : Fin n → ℝ) :=
  fun i => MvPolynomial.eval (Sum.elim x y) (eqn C L q i)

def diagonal (q : Fin n → Code m D) (x : σ → ℝ) (y : Fin n → ℝ) (i : Fin n) :=
  (atInput ((L (C i).1).eqn (q i)) (args C x y i)).derivative.eval (y i)

theorem evaluate (q : Fin n → Code m D) (x : σ → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    equations C L q x y i =
    (atInput ((L (C i).1).eqn (q i)) (args C x y i)).eval (y i) := by
  exact wire_eval _ _ _ _

theorem degree (q : Fin n → Code m D) (i : Fin n) :
    (eqn C L q i).totalDegree ≤ D :=
  (((L (C i).1).degree (q i)).wire_le _ _).trans (Nat.sub_le _ _)

theorem diff (q : Fin n → Code m D) (x : σ → ℝ) (y : Fin n → ℝ) :
    DifferentiableAt ℝ (equations C L q x) y := by
  apply differentiableAt_pi.mpr
  intro i
  have h (w : σ ⊕ Fin n) : AnalyticAt ℝ (fun v : Fin n → ℝ => Sum.elim x v w) y := by
    cases w with
    | inl u => exact analyticAt_const
    | inr j => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).analyticAt y
  exact (AnalyticAt.aeval_mvPolynomial (f := fun v : Fin n → ℝ => Sum.elim x v)
    h (eqn C L q i)).differentiableAt

theorem earlier_args (hC : Earlier C) (x : σ → ℝ) (y v : Fin n → ℝ) (t : ℝ) (i : Fin n)
    (hv : ∀ j, j < i → v j = 0) :
    args C x (y+t • v) i = args C x y i := by
  funext l
  simp only [args, Function.comp_apply]
  cases e : (C i).2 l with
  | inl u => rfl
  | inr j => simp [hv _ (hC _ _ _ e)]

theorem triangular (hC : Earlier C) (q : Fin n → Code m D) (x : σ → ℝ)
    (y v : Fin n → ℝ) (i : Fin n) (hv : ∀ j, j < i → v j = 0) :
    fderiv ℝ (equations C L q x) y v i = diagonal C L q x y i * v i := by
  let γ : ℝ → Fin n → ℝ := fun t => y+t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hγ0 : γ 0 = y := by simp [γ]
  let f := equations C L q x
  have hf : HasFDerivAt f (fderiv ℝ f y) (γ 0) := by
    rw [hγ0]
    exact (diff C L q x y).hasFDerivAt
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have h1 := π.hasFDerivAt.comp_hasDerivAt 0 (hf.comp_hasDerivAt 0 hγ)
  let p := atInput ((L (C i).1).eqn (q i)) (args C x y i)
  have h2 := (p.hasDerivAt ((π ∘ γ) 0)).comp 0 (π.hasFDerivAt.comp_hasDerivAt 0 hγ)
  have he : ⇑π ∘ f ∘ γ = (fun t => p.eval t) ∘ ⇑π ∘ γ := by
    funext t
    change equations C L q x (y+t • v) i = p.eval ((y+t • v) i)
    rw [evaluate, earlier_args C hC x y v t i hv]
  rw [he] at h1
  have h := h1.unique h2
  simp only [Function.comp_apply, hγ0] at h
  exact h

theorem bijective (hC : Earlier C) (q : Fin n → Code m D) (x : σ → ℝ) (y : Fin n → ℝ)
    (hreg : ∀ i, diagonal C L q x y i ≠ 0) :
    Function.Bijective (fderiv ℝ (equations C L q x) y) := by
  let T := (fderiv ℝ (equations C L q x) y).toLinearMap
  have h : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    funext i
    change v i = 0
    refine (wellFounded_lt (α := Fin n)).induction (C := fun j => v j = 0) i ?_
    intro j hj
    have h0 : fderiv ℝ (equations C L q x) y v j = 0 := congrFun hv j
    rw [triangular C L hC q x y v j hj] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hreg j)
  exact ⟨h, LinearMap.injective_iff_surjective.mp h⟩

/-- Simultaneous regular lifting for an actual finite circuit run.
The full Jacobian in all output coordinates is invertible. -/
theorem lift (hC : Earlier C) (x : σ → ℝ) (y : Fin n → ℝ) (hr : Run C L x y) :
    ∃ q : Fin n → Code m D, Cert C L q x y ∧
      (∀ i, (eqn C L q i).totalDegree ≤ D) ∧ equations C L q x y = 0 ∧
      Function.Bijective (fderiv ℝ (equations C L q x) y) := by
  choose q hq using fun i => (L (C i).1).lift _ _ (hr i)
  refine ⟨q,hq,degree C L q,?_,bijective C L hC q x y (fun i => (hq i).regular)⟩
  funext i
  rw [evaluate]
  exact (hq i).2.2.1

end Circuit
end Feasibility.Gate
