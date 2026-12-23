import Feasibility.HighPrecision
import Feasibility.MeasureLipTypes
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # A Borel full-halfspace oracle realizing exactly the same run

For a fixed deterministic execution, retain every reply on the countable
set of its queries and use radial support elsewhere. This works even if
the execution is infinite. The machine is free to use both the normal and
the offset of a reply.
-/
noncomputable section
namespace Feasibility.FixedReplay
open BlockWitness Survivors Survivors.Trial.ScaleBox Free
open scoped RealInnerProductSpace
variable {n : ℕ} {S : Type*} {z : Vec n} {ε R A : ℝ}
    {O : Table (Vec n)} {f : S → Action (Vec n) S} {s : S}

/-- A reply is either membership or a vector and a real offset. -/
def BorelReply (O : Table (Vec n)) : Prop :=
  Measurable (fun x => (O x).map (fun c => (c.a,c.b)))

private def base (z : Vec n) (ε : ℝ) : Table (Vec n) :=
  fun x => if ‖x - z‖ ≤ ε then none else some (radial z x ε)

private theorem base_valid (z : Vec n) (he : 0 ≤ ε) : Valid (base z ε) z ε := by
  intro x
  by_cases h : ‖x-z‖ ≤ ε
  · simpa only [base,if_pos h] using h
  · simpa only [base,if_neg h] using radial_valid he (lt_of_not_ge h)

private theorem base_borel (z : Vec n) (ε : ℝ) : BorelReply (base z ε) := by
  have hc : Continuous (fun x : Vec n => x-z) := continuous_id.sub continuous_const
  have ha : Continuous (fun x : Vec n => ⟪x-z,z⟫ + ‖x-z‖ * ε) :=
    (hc.inner continuous_const).add (hc.norm.mul continuous_const)
  unfold BorelReply
  simp only [base,apply_ite (Option.map (fun c : Cut (Vec n) => (c.a,c.b))),Option.map_none,Option.map_some,radial]
  exact Measurable.ite (measurableSet_le hc.norm.measurable measurable_const)
    measurable_const (measurable_some (hc.measurable.prodMk ha.measurable))

theorem measurable_replay (f : S → Action (Vec n) S) (s : S) (he : 0 ≤ ε)
    (hv : Valid O z ε) :
    ∃ U, Valid U z ε ∧ BorelReply U ∧ ∀ k, run f U s k = run f O s k := by
  classical
  let loc : Action (Vec n) S → Vec n := fun a => match a with
    | .ask x _ => x
    | _ => 0
  let q := fun i => loc (f (run f O s i).1)
  let U := fun x => if x ∈ Set.range q then O x else base z ε x
  refine ⟨U,?_,?_,?_⟩
  · intro x
    unfold U
    by_cases hx : x ∈ Set.range q
    · rw [if_pos hx]; exact hv x
    · rw [if_neg hx]; exact base_valid z he x
  · apply (show Measurable _ from base_borel z ε).measurable_of_countable_ne
    apply (Set.countable_range q).mono
    intro x h
    by_cases hx : x ∈ Set.range q
    · exact hx
    · exact False.elim (h (by simp only [U,if_neg hx]))
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [run,run,ih]
      unfold advance
      cases ha : f (run f O s k).1 with
      | ask w next =>
        have hw : w ∈ Set.range q := ⟨k,by simp [q,ha,loc]⟩
        simp only [U,if_pos hw]
      | _ => rfl

def BorelCorrect (f : S → Action (Vec n) S) (s : S) (R ε : ℝ) :=
  ∀ z, Box n R ε z → ∀ O, Valid O z ε → BorelReply O →
    ∀ k, Safe z ε (f (run f O s k).1)

def BorelTerminates (f : S → Action (Vec n) S) (s : S) (R ε : ℝ) :=
  ∀ z, Box n R ε z → ∀ O, Valid O z ε → BorelReply O →
    ∃ (k : ℕ) (w : Vec n), f (run f O s k).1 = .output w

def BorelBudget (f : S → Action (Vec n) S) (s : S) (A R ε : ℝ) :=
  ∀ z, Box n R ε z → ∀ O, Valid O z ε → BorelReply O → ∀ k w,
    f (run f O s k).1 = .output w → ((run f O s k).2.2:ℝ) ≤ A * n * Real.log (n*R/ε)

theorem BorelCorrect.all (h : BorelCorrect f s R ε) (he : 0 ≤ ε) :
    Correct f s (Box n R ε) ε := by
  intro z hz O hv k
  obtain ⟨U,hu,hb,hr⟩ := measurable_replay f s he hv
  rw [← hr]
  exact h z hz U hu hb k

theorem BorelTerminates.all (h : BorelTerminates f s R ε) (he : 0 ≤ ε) :
    Terminates f s (Box n R ε) ε := by
  intro z hz O hv
  obtain ⟨U,hu,hb,hr⟩ := measurable_replay f s he hv
  obtain ⟨k,w,hw⟩ := h z hz U hu hb
  exact ⟨k,w,by rwa [← hr]⟩

theorem BorelBudget.all (h : BorelBudget f s A R ε) (he : 0 ≤ ε) :
    Budget f s A R ε := by
  intro z hz O hv k w
  obtain ⟨U,hu,hb,hr⟩ := measurable_replay f s he hv
  rw [← hr]
  exact h z hz U hu hb k w

end Feasibility.FixedReplay

namespace Feasibility.Survivors.Trial.PartialOp
open BlockWitness FixedReplay Real
open ScaleBox (Box)
variable {a b m D : ℕ} (ι : Type) [Fintype ι]


theorem borel_joint (ha : 3 ≤ a) (hm : 1 ≤ m) (hD : 2 ≤ D) (b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ R ε : ℝ, 0 < R → 0 < ε → (n:ℝ) ≤ log (R/ε) →
    ∀ (lib : ι → PartialOp a b m D) (K H : Type) (code : K → Command n a b K H ι)
      (start : Option K × (H → ℝ)),
    let f := (machine lib code).step
    BorelCorrect f start R ε → BorelTerminates f start R ε →
    ∃ (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      Box n R ε z ∧ Valid O z ε ∧ BorelReply O ∧ f (run f O start k).1 = .output w ∧ ‖w-z‖ ≤ ε ∧
      c * (n:ℝ)^3 * log (n*R/ε) ≤
        ((run f O start k).2.1:ℝ) + (n:ℝ)*(run f O start k).2.2 := by
  obtain ⟨c,hc,N,h⟩ := joint ι ha hm hD b
  refine ⟨c,hc,N,?_⟩
  intro n hn R ε hR he hl lib K H code start f hsafe hterm
  obtain ⟨z,O,k,w,hz,hv,ho,hw,hcost⟩ := h n hn R ε hR he hl lib K H code start
    (hsafe.all he.le) (hterm.all he.le)
  obtain ⟨U,hu,hb,hr⟩ := measurable_replay f start he.le hv
  refine ⟨z,U,k,w,hz,hu,hb,?_⟩
  rw [hr]
  exact ⟨ho,hw,hcost⟩

theorem borel_high_precision (ha : 3 ≤ a) (hm : 1 ≤ m) (hD : 2 ≤ D) (b : ℕ)
    {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ R ε : ℝ, 0 < R → 0 < ε → (n:ℝ) ≤ log (R/ε) →
    ∀ (lib : ι → PartialOp a b m D) (K H : Type) (code : K → Command n a b K H ι)
      (start : Option K × (H → ℝ)),
    let f := (machine lib code).step
    BorelCorrect f start R ε → BorelTerminates f start R ε →
    BorelBudget f start A R ε →
    ∃ (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      Box n R ε z ∧ Valid O z ε ∧ BorelReply O ∧ f (run f O start k).1 = .output w ∧ ‖w-z‖ ≤ ε ∧
      0 < (run f O start k).2.2 ∧
      c * (n:ℝ)^3 * log (n*R/ε) ≤ ((run f O start k).2.1:ℝ) ∧
      c' * (n:ℝ)^2 ≤ ((run f O start k).2.1:ℝ) / (run f O start k).2.2 := by
  obtain ⟨c,hc,c',hc',N,h⟩ := high_precision ι ha hm hD b hA
  refine ⟨c,hc,c',hc',N,?_⟩
  intro n hn R ε hR he hl lib K H code start f hsafe hterm hcap
  obtain ⟨z,O,k,w,hz,hv,ho,hw,hcost⟩ := h n hn R ε hR he hl lib K H code start
    (hsafe.all he.le) (hterm.all he.le) (hcap.all he.le)
  obtain ⟨U,hu,hb,hr⟩ := measurable_replay f start he.le hv
  refine ⟨z,U,k,w,hz,hu,hb,?_⟩
  rw [hr]
  exact ⟨ho,hw,hcost⟩

end Feasibility.Survivors.Trial.PartialOp
