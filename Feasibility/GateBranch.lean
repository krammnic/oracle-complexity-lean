import Feasibility.GateRegular

/-!
# A guarded branch from a finite scalar circuit

The additional strict tests can include the signed oracle rejection
inequalities. Extra analytic equalities and noncollisions handle repeats
without charging the noncollisions to the polynomial barrier. Invalid
sign tables are excluded by a single constant guard.
-/
noncomputable section
namespace Feasibility.Gate.Circuit
open BlockWitness Set

structure Extra (p M Z K D : ℕ) where
  P : Fin M → (Fin p → ℝ) → ℝ
  degree : ∀ j, Grid.Poly D (P j)
  zero : Fin Z → Vec p → ℝ
  fresh : Fin K → Vec p → ℝ
  zeroAnalytic : ∀ i x, AnalyticAt ℝ (zero i) x
  freshAnalytic : ∀ i x, AnalyticAt ℝ (fresh i) x

variable {σ ι : Type} {r p a n m D M Z K : ℕ}
  (C : Circuit σ ι n a) (L : ι → Graph (Fin a) m D) (q : Fin n → Code m D)
  (e : Layout p r n) (v : Sources σ r) (R : Extra p M Z K D)

def Extra.Valid (x : Vec p) :=
  (∀ i, 0 < R.P i x) ∧ (∀ i, R.zero i x = 0) ∧ (∀ i, R.fresh i x ≠ 0)

abbrev Index (n m M : ℕ) := ((Fin n × Option (Fin m)) ⊕ Fin M) ⊕ Unit

def index : Fin (n*(m+1)+M+1) ≃ Index n m M :=
  (Fintype.equivFinOfCardEq (by simp [Index])).symm

def zindex : Fin (n*m+Z) ≃ (Fin n × Fin m) ⊕ Fin Z :=
  (Fintype.equivFinOfCardEq (by simp)).symm

open scoped Classical in
def acceptValue : ℝ := if accepted C L q then 1 else 0

open scoped Classical in
theorem acceptValue_pos : 0 < acceptValue C L q ↔ accepted C L q := by
  unfold acceptValue
  split <;> simp_all

def testAt (i : Index n m M) (x : Fin p → ℝ) : ℝ :=
  Sum.elim (Sum.elim (fun j => guard C L q j (v.wires e x)) (fun j => R.P j x))
    (fun _ => acceptValue C L q) i

def tests (i : Fin (n*(m+1)+M+1)) := testAt C L q e v R (index i)

def zeros (i : Fin (n*m+Z)) (x : Vec p) :=
  Sum.elim (fun j => zero C L q j (v.values (e x))) (fun j => R.zero j x) (zindex i)

theorem tests_joint {I : Type} (v : (I → ℝ) → Sources σ r)
    (R : (I → ℝ) → Extra p M Z K D) (y : (I → ℝ) → Vec p)
    (hv : ∀ i, Grid.Poly 1 (fun t => (v t).wires e (y t) i))
    (hR : ∀ i, Grid.Poly D (fun t => (R t).P i (y t)))
    (j : Fin (n*(m+1)+M+1)) :
    Grid.Poly D (fun t => tests C L q e (v t) (R t) j (y t)) := by
  unfold tests
  generalize index j = i
  rcases i with (i|i)|_
  · exact (guard_poly C L q i).affine (fun t => (v t).wires e (y t)) hv
  · exact hR i
  · exact (Grid.Poly.const (acceptValue C L q)).up (Nat.zero_le _)

theorem tests_poly (i : Fin (n*(m+1)+M+1)) : Grid.Poly D (tests C L q e v R i) :=
  tests_joint C L q e (fun _ => v) (fun _ => R) (coords p).symm (v.affine e) R.degree i

theorem tests_pos (x : Vec p) : (∀ i, 0 < tests C L q e v R i x) ↔
    ((∀ j, 0 < guard C L q j (v.values (e x))) ∧ (∀ j, 0 < R.P j x)) ∧
    accepted C L q := by
  unfold tests
  rw [Equiv.forall_congr_right (index (n:=n) (m:=m) (M:=M))
    (q := fun i => 0 < testAt C L q e v R i x)]
  simp only [Sum.forall, testAt, Sum.elim_inl, Sum.elim_inr, acceptValue_pos, forall_const]
  rfl

theorem zeros_eq (x : Vec p) : (∀ i, zeros C L q e v R i x = 0) ↔
    (∀ j, zero C L q j (v.values (e x)) = 0) ∧ (∀ j, R.zero j x = 0) := by
  unfold zeros
  rw [Equiv.forall_congr_right (zindex (n:=n) (m:=m) (Z:=Z))
    (q := fun i => Sum.elim (fun j => zero C L q j (v.values (e x)))
      (fun j => R.zero j x) i = 0)]
  exact Sum.forall

theorem zeros_analytic (i : Fin (n*m+Z)) (x : Vec p) :
    AnalyticAt ℝ (zeros C L q e v R i) x := by
  unfold zeros
  generalize zindex i = k
  cases k with
  | inl j =>
    exact ((zero_poly C L q j).analytic_comp v.values _ (v.analytic _)).comp (e.analyticAt x)
  | inr j => exact R.zeroAnalytic j x

def branch (hC : Earlier C) :
    Branch (input e) (Vec n) (Fin (n*m+Z)) (Fin K) where
  W := ⋂ i, {x | 0 < tests C L q e v R i x}
  openW := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun x =>
      ((tests_poly C L q e v R i).analytic_comp (coords p) x (fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) j).analyticAt x)).continuousAt)
  g := vectorMap C L q e v
  analytic := vector_analytic C L q e v
  rank x hx _ := full_rank C L q e v hC x
    (((tests_pos C L q e v R x).mp (mem_iInter.mp hx)).1.1)
  zero := zeros C L q e v R
  fresh := R.fresh
  zeroAnalytic := zeros_analytic C L q e v R
  freshAnalytic := R.freshAnalytic

theorem guards (hC : Earlier C) (x : Vec p) :
    x ∈ (branch C L q e v R hC).W ↔ ∀ i, 0 < tests C L q e v R i x := mem_iInter

theorem vector_zero (x : Vec p) : vectorMap C L q e v x = 0 ↔
    equations C L q (v.read (input e x)) (e x).2 = 0 :=
  map_eq_zero_iff _ (coords n).symm.injective

theorem path_iff (hC : Earlier C) (x : Vec p) :
    x ∈ (branch C L q e v R hC).path ↔
      Cert C L q (v.read (input e x)) (e x).2 ∧ R.Valid x := by
  change (x ∈ (branch C L q e v R hC).W ∧
    x ∈ ⋂ i, {z | R.fresh i z ≠ 0}) ∧
    (vectorMap C L q e v x = 0 ∧ x ∈ ⋂ i, {z | zeros C L q e v R i z = 0}) ↔ _
  rw [guards, tests_pos, vector_zero, mem_iInter,mem_iInter]
  simp only [mem_setOf_eq, zeros_eq, cert_iff, Extra.Valid,Sources.values,input]
  tauto

theorem run_iff (hC : Earlier C) (x : Vec p) :
    (∃ q, x ∈ (branch C L q e v R hC).path) ↔
      Run C L (v.read (input e x)) (e x).2 ∧ R.Valid x := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨hc,hr⟩ := (path_iff C L q e v R hC x).mp hq
    exact ⟨cert_run C L q _ _ hc,hr⟩
  · rintro ⟨hc,hr⟩
    obtain ⟨q,hq,_⟩ := lift C L hC _ _ hc
    exact ⟨q,(path_iff C L q e v R hC x).mpr ⟨hq,hr⟩⟩

end Feasibility.Gate.Circuit
