import Feasibility.GateChecks
import Feasibility.BlockCubeLabels

/-!
# Removing collisions and repeats from the strict guards

A fixed label either selects an old cut or requests a new menu cut.
Only the new cut needs a strict rejection test. Equality to an old
query, freshness against the entire table, and consistency between
entries with different labels are compiled into two analytic scalars.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open FixedReplay BlockWitness
variable {p n d k q : ℕ}

def Reply (A : Slots (Vec n) k) (M : Tag d → Cut (Vec n)) (w : Vec n)
    (c : Cut (Vec n)) : Label d k → Prop
  | .inl i => ∃ v, A i = some (v,c)
  | .inr j => c = M j ∧ Reject c w

namespace Checks
variable (W : Vec p → Vec n) (hW : ∀ x, AnalyticAt ℝ W x)

def old : Option (Vec n × Cut (Vec n)) → Checks p
  | none => empty p
  | some (v,_) => same W (fun _ => v) hW (fun _ => analyticAt_const)

def fresh : Option (Vec n × Cut (Vec n)) → Checks p
  | none => empty p
  | some (v,_) => distinct W (fun _ => v) hW (fun _ => analyticAt_const)

theorem old_iff (t : Option (Vec n × Cut (Vec n))) (c : Cut (Vec n)) (x : Vec p) :
    t = some (W x,c) ↔ (∃ v, t = some (v,c)) ∧ (old W hW t).Holds x := by
  rcases t with _|⟨v,a⟩
  · simp
  · simp [old,same_iff,eq_comm,and_comm]

theorem fresh_iff (t : Option (Vec n × Cut (Vec n))) (x : Vec p) :
    (fresh W hW t).Holds x ↔ ∀ v a, t = some (v,a) → W x ≠ v := by
  rcases t with _|⟨v,a⟩
  · simp [fresh]
  · simp [fresh,distinct_iff]

def entry (A : Slots (Vec n) k) : Label d k → Checks p
  | .inl i => old W hW (A i)
  | .inr _ => all (fun i => fresh W hW (A i))

theorem entry_iff (A : Slots (Vec n) k) (M : Tag d → Cut (Vec n)) (x : Vec p)
    (c : Cut (Vec n)) (j : Label d k) :
    Entry A M (W x) c j ↔ Reply A M (W x) c j ∧ (entry W hW A j).Holds x := by
  cases j with
  | inl i => exact old_iff W hW _ _ _
  | inr j => simp only [Entry,Reply,entry,all_iff,fresh_iff,and_assoc]

def oracle (A : Slots (Vec n) k) (J : Fin q → Label d k)
    (W : ℕ → Vec p → Vec n) (hW : ∀ i x, AnalyticAt ℝ (W i) x) (l : ℕ) : Checks p :=
  (all fun i : Fin q => whenTrue (i.val < l) (entry (W i) (hW i) A (J i))).conj
    (all fun i : Fin q => all fun j : Fin q =>
      whenTrue (i.val < l ∧ j.val < l ∧ J i ≠ J j)
        (distinct (W i) (W j) (hW i) (hW j)))

end Checks

theorem checked_iff (A : Slots (Vec n) k) (M : Tag d → Cut (Vec n)) (J : Fin q → Label d k)
    (W : ℕ → Vec p → Vec n) (hW : ∀ i x, AnalyticAt ℝ (W i) x) (C : ℕ → Cut (Vec n))
    (l : ℕ) (x : Vec p) :
    Checked A M J (fun i => W i x) C l ↔
      (∀ i : Fin q, i.val < l → Reply A M (W i x) (C i) (J i)) ∧
        (Checks.oracle A J W hW l).Holds x := by
  simp only [Checked,Checks.oracle,Checks.conj_iff,Checks.all_iff,Checks.whenTrue_iff,
    Checks.distinct_iff,and_imp]
  constructor
  · rintro ⟨he,hj⟩
    have h (i : Fin q) hi := (Checks.entry_iff (W i) (hW i) A M x (C i) (J i)).mp (he i hi)
    exact ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2,hj⟩
  · rintro ⟨hr,he,hj⟩
    exact ⟨fun i hi => (Checks.entry_iff _ (hW i) _ _ _ _ _).mpr ⟨hr i hi,he i hi⟩,hj⟩

end Feasibility.Survivors.Trial
