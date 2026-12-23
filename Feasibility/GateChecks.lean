import Feasibility.GateProgram

/-!
# Compressing analytic equalities and noncollisions

Any finite list of analytic equalities is a single sum of squares, and any
finite list of analytic disequalities is a single product. This includes
comparisons with every old query point, irrespective of the table size.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.Checks
open BlockWitness
variable {p n : ℕ} {I J : Type*}

def Holds (H : Checks p) (x : Vec p) := H.eqn x = 0 ∧ H.neq x ≠ 0

@[simp] theorem empty_holds (x : Vec p) : (empty p).Holds x := by simp [Holds,empty]

def conj (H K : Checks p) : Checks p where
  eqn x := (H.eqn x)^2 + (K.eqn x)^2
  neq x := H.neq x * K.neq x
  analytic x := ((H.analytic x).pow 2).add ((K.analytic x).pow 2)
  regular x := (H.regular x).mul (K.regular x)

theorem conj_iff (H K : Checks p) (x : Vec p) :
    (H.conj K).Holds x ↔ H.Holds x ∧ K.Holds x := by
  simp only [Holds,conj,add_eq_zero_iff_of_nonneg (sq_nonneg (H.eqn x)) (sq_nonneg (K.eqn x)),
    sq_eq_zero_iff, mul_ne_zero_iff]
  tauto

open scoped Classical in
def whenTrue (P : Prop) (H : Checks p) : Checks p := if P then H else empty p

theorem whenTrue_iff (P : Prop) (H : Checks p) (x : Vec p) :
    (whenTrue P H).Holds x ↔ (P → H.Holds x) := by
  by_cases h : P <;> simp [whenTrue,h]

def ofFinite [Fintype I] [Fintype J] (F : I → Vec p → ℝ) (G : J → Vec p → ℝ)
    (hF : ∀ i x, AnalyticAt ℝ (F i) x) (hG : ∀ i x, AnalyticAt ℝ (G i) x) :
    Checks p where
  eqn x := ∑ i, (F i x)^2
  neq x := ∏ j, G j x
  analytic x := Finset.analyticAt_sum Finset.univ
    (f := fun i z => (F i z)^2) (fun i _ => (hF i x).pow 2)
  regular x := Finset.analyticAt_prod Finset.univ (f := G) (fun j _ => hG j x)

theorem ofFinite_iff [Fintype I] [Fintype J] (F : I → Vec p → ℝ) (G : J → Vec p → ℝ)
    (hF : ∀ i x, AnalyticAt ℝ (F i) x) (hG : ∀ i x, AnalyticAt ℝ (G i) x) (x : Vec p) :
    (ofFinite F G hF hG).Holds x ↔ (∀ i, F i x = 0) ∧ (∀ j, G j x ≠ 0) := by
  simp only [Holds,ofFinite,Finset.prod_ne_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),sq_eq_zero_iff,
    Finset.mem_univ,forall_const]

def all [Fintype I] (H : I → Checks p) : Checks p :=
  ofFinite (fun i => (H i).eqn) (fun i => (H i).neq) (fun i => (H i).analytic)
    (fun i => (H i).regular)

theorem all_iff [Fintype I] (H : I → Checks p) (x : Vec p) :
    (all H).Holds x ↔ ∀ i, (H i).Holds x := by
  unfold all
  rw [ofFinite_iff]
  exact forall_and.symm

variable (f g : Vec p → Vec n)
    (hf : ∀ x, AnalyticAt ℝ f x) (hg : ∀ x, AnalyticAt ℝ g x)

theorem sq_analytic (x : Vec p) (hf : ∀ x, AnalyticAt ℝ f x)
    (hg : ∀ x, AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun z => ‖f z-g z‖^2) x := by
  have he : (fun z => ‖f z-g z‖^2) =
      fun z => Gate.radial (f z-g z) - 1 := by
    ext z; simp [Gate.radial]
  rw [he]
  exact ((Gate.radial_at _).comp ((hf x).sub (hg x))).sub analyticAt_const

def same : Checks p :=
  ⟨fun x => ‖f x-g x‖^2,fun _ => 1,fun x => sq_analytic f g x hf hg,
    fun _ => analyticAt_const⟩

def distinct : Checks p :=
  ⟨fun _ => 0,fun x => ‖f x-g x‖^2,fun _ => analyticAt_const,
    fun x => sq_analytic f g x hf hg⟩

theorem same_iff (x : Vec p) :
    (same f g hf hg).Holds x ↔ f x = g x := by
  simp [same,Holds,sq_eq_zero_iff,sub_eq_zero]

theorem distinct_iff (x : Vec p) :
    (distinct f g hf hg).Holds x ↔ f x ≠ g x := by
  simp [distinct,Holds,sq_eq_zero_iff,sub_eq_zero]

end Feasibility.Survivors.Trial.Checks
