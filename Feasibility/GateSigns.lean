import Feasibility.GateDegree

/-!
# Splitting the sign table into strict guards and equalities

In the continuation argument only the strict tests contribute to the
barrier. A derivative orientation uses one more strict test per gate.
All tests use the original wire variables, even at a multiple root.
-/
noncomputable section
namespace Feasibility.Gate
open Polynomial

def strictTest (v : Fin 3) (x : ℝ) := if v = 0 then -x else if v = 1 then 1 else x
def zeroTest (v : Fin 3) (x : ℝ) := if v = 1 then x else 0
def directed (b : Bool) (x : ℝ) := if b then x else -x

theorem sign_iff (v : Fin 3) (x : ℝ) :
    sign x = v ↔ 0 < strictTest v x ∧ zeroTest v x = 0 := by
  rcases lt_trichotomy x 0 with h|h|h
  · fin_cases v <;> simp [sign,h,strictTest,zeroTest,h.ne,not_lt.mpr h.le]
  · subst x; fin_cases v <;> simp [sign,strictTest,zeroTest]
  · fin_cases v <;> simp [sign,h,strictTest,zeroTest,h.ne',not_lt.mpr h.le]

theorem directed_iff (b : Bool) (x : ℝ) : orientation b x ↔ 0 < directed b x := by
  cases b <;> simp [orientation,directed]

variable {I : Type} {D : ℕ} {f : (I → ℝ) → ℝ}

theorem poly_directed (hf : Grid.Poly D f) (b : Bool) :
    Grid.Poly D (fun x => directed b (f x)) := by
  cases b
  · simpa [directed] using hf.scale (-1)
  · exact hf

theorem poly_strict (hf : Grid.Poly D f) (v : Fin 3) :
    Grid.Poly D (fun x => strictTest v (f x)) := by
  fin_cases v
  · simpa [strictTest] using hf.scale (-1)
  · exact (Grid.Poly.const 1).up (Nat.zero_le _)
  · exact hf

theorem poly_zero (hf : Grid.Poly D f) (v : Fin 3) :
    Grid.Poly D (fun x => zeroTest v (f x)) := by
  unfold zeroTest
  split
  · exact hf
  · exact (Grid.Poly.const 0).up (Nat.zero_le _)

namespace Circuit
variable {σ ι : Type} {a n m : ℕ}
  (C : Circuit σ ι n a) (L : ι → Graph (Fin a) m D) (q : Fin n → Code m D)

def accepted := ∀ i, (L (C i).1).accepts (q i).2.2.2

def test (i : Fin n) (k : Fin m) (z : σ ⊕ Fin n → ℝ) :=
  MvPolynomial.eval z (wire (C i).2 (Sum.inr i) ((L (C i).1).tests k))

def derivTest (i : Fin n) (z : σ ⊕ Fin n → ℝ) :=
  MvPolynomial.eval z (wire (C i).2 (Sum.inr i)
    (derivative ((L (C i).1).eqn (q i))))

def guard (j : Fin n × Option (Fin m)) (z : σ ⊕ Fin n → ℝ) :=
  match j.2 with
  | none => directed (q j.1).2.2.1 (derivTest C L q j.1 z)
  | some k => strictTest ((q j.1).2.2.2 k) (test C L j.1 k z)

def zero (j : Fin n × Fin m) (z : σ ⊕ Fin n → ℝ) :=
  zeroTest ((q j.1).2.2.2 j.2) (test C L j.1 j.2 z)

theorem test_poly (i : Fin n) (k : Fin m) : Grid.Poly D (test C L i k) :=
  Grid.Poly.of_mv _ (((L (C i).1).bounded k).wire_le _ _)

theorem deriv_poly (i : Fin n) : Grid.Poly D (derivTest C L q i) :=
  Grid.Poly.of_mv _ (((((L (C i).1).degree (q i)).iterate 1).wire_le _ _).trans
    ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))

theorem guard_poly (j : Fin n × Option (Fin m)) : Grid.Poly D (guard C L q j) := by
  rcases j with ⟨i,_|k⟩
  · exact poly_directed (deriv_poly C L q i) _
  · exact poly_strict (test_poly C L i k) _

theorem zero_poly (j : Fin n × Fin m) : Grid.Poly D (zero C L q j) :=
  poly_zero (test_poly C L j.1 j.2) _

variable (x : σ → ℝ) (y : Fin n → ℝ)

theorem deriv_eq (i : Fin n) : derivTest C L q i (Sum.elim x y) = diagonal C L q x y i := by
  simp only [derivTest,wire_eval,diagonal,atInput,derivative_map]
  rfl

theorem regular_guard (h : ∀ j, 0 < guard C L q j (Sum.elim x y)) (i : Fin n) :
    diagonal C L q x y i ≠ 0 := by
  have hs : 0 < directed (q i).2.2.1 (derivTest C L q i (Sum.elim x y)) := h (i,none)
  rw [deriv_eq] at hs
  intro he
  simp [directed,he] at hs

theorem cert_iff : Cert C L q x y ↔ accepted C L q ∧ equations C L q x y = 0 ∧
    (∀ j, 0 < guard C L q j (Sum.elim x y)) ∧ (∀ j, zero C L q j (Sum.elim x y) = 0) := by
  have ht (i : Fin n) (k : Fin m) :
      test C L i k (Sum.elim x y) =
      (atInput ((L (C i).1).tests k) (args C x y i)).eval (y i) := wire_eval _ _ _ _
  constructor
  · intro h
    refine ⟨fun i => (h i).1,?_,?_,?_⟩
    · funext i
      rw [evaluate]
      exact (h i).2.2.1
    · rintro ⟨i,_|k⟩
      · change 0 < directed (q i).2.2.1 (derivTest C L q i (Sum.elim x y))
        rw [deriv_eq,← directed_iff]
        exact (h i).2.2.2
      · change 0 < strictTest ((q i).2.2.2 k) (test C L i k (Sum.elim x y))
        rw [ht]
        exact ((sign_iff _ _).mp ((h i).2.1 k)).1
    · rintro ⟨i,k⟩
      change zeroTest ((q i).2.2.2 k) (test C L i k (Sum.elim x y)) = 0
      rw [ht]
      exact ((sign_iff _ _).mp ((h i).2.1 k)).2
  · rintro ⟨ha,he,hg,hz⟩ i
    refine ⟨ha i,fun k => ?_,?_,?_⟩
    · rw [← ht,sign_iff]
      exact ⟨hg (i,some k),hz (i,k)⟩
    · rw [← evaluate C L q x y i,he]; rfl
    · change orientation _ (diagonal C L q x y i)
      rw [← deriv_eq,directed_iff]
      exact hg (i,none)

theorem cert_run (h : Cert C L q x y) : Run C L x y := by
  intro i
  unfold Graph.Valid
  rw [funext (h i).2.1]
  exact (h i).1

end Circuit
end Feasibility.Gate
