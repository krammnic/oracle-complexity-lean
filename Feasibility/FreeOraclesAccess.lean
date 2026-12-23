import Mathlib.Data.Nat.Basic

/-!
# An exact accounting rule for adaptive oracle access

An Access derivation is a well-founded decision tree. A leaf has a fixed
answer and cost zero. At an internal node the next point is fixed before
reading the reply and must be allowed. The reply determines the next
subtree. Correctness is required as equality of functions on all oracles,
including those that fail the problem promises.
-/
namespace Feasibility.Free

inductive Access {X A Y : Type} (allowed : X → Prop) : ((X → A) → Y × ℕ) → Prop
  | done (y : Y) : Access allowed (fun _ => (y,0))
  | ask (q : X) (hq : allowed q) (tail : A → (X → A) → Y × ℕ)
      (ht : ∀ a, Access allowed (tail a)) :
      Access allowed (fun F => let p := tail (F q) F; (p.1,p.2+1))

namespace Access
variable {X A Y Z : Type} {allowed : X → Prop} {k : (X → A) → Y × ℕ}

theorem bind (hk : Access allowed k) {f : Y → (X → A) → Z × ℕ}
    (hf : ∀ y, Access allowed (f y)) :
    Access allowed (fun F => let p := k F; let s := f p.1 F; (s.1,p.2+s.2)) := by
  induction hk with
  | done y => simpa only [Nat.zero_add] using hf y
  | ask q hq tail _ ih =>
    have h := Access.ask q hq _ ih
    simpa only [Nat.add_right_comm _ 1] using h

theorem map (hk : Access allowed k) (g : Y → Z) :
    Access allowed (fun F => let p := k F; (g p.1,p.2)) :=
  hk.bind (f := fun y _ => (g y,0)) (fun _ => Access.done _)

theorem one (q : X) (hq : allowed q) (g : A → Y) :
    Access allowed (fun F => (g (F q),1)) :=
  Access.ask q hq (fun a _ => (g a,0)) (fun _ => Access.done _)

end Access
end Feasibility.Free
