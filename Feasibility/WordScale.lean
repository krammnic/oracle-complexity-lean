import Feasibility.BlockCubeTrace

/-!
# Changing the box radius at the oracle interface

Dividing each query and output by R requires multiplying the returned
offset by R, leaving the normal alone. The forcing relation for all
finite traces commutes with this change.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.ScaleBox
open FixedReplay BlockWitness
variable {n m q l i j : ℕ} {S : Type*} {s t : S} {R : ℝ}
    {f : S → Action (Vec n) S} {W : ℕ → Vec n} {C : ℕ → Cut (Vec n)}

def scaleCut (R : ℝ) (c : Cut (Vec n)) : Cut (Vec n) := ⟨c.a,R*c.b⟩

def step (R : ℝ) (f : S → Action (Vec n) S) (s : S) : Action (Vec n) S :=
  match f s with
  | .scalar t => .scalar t
  | .ask w k => .ask (R⁻¹ • w) (fun o => k (o.map (scaleCut R)))
  | .output w => .output (R⁻¹ • w)
  | .negative => .negative
  | .invalid => .invalid

theorem mul_iff (hR : 0 < R) (x y : Vec n) :
    R⁻¹ • x = y ↔ x = R • y := by
  constructor
  · rintro rfl; rw [smul_inv_smul₀ hR.ne']
  · rintro rfl; rw [inv_smul_smul₀ hR.ne']

theorem scalar_iff : step R f s = .scalar t ↔ f s = .scalar t := by
  cases h : f s <;> simp [step,h]

theorem negative_iff : step R f s = .negative ↔ f s = .negative := by
  cases h : f s <;> simp [step,h]

theorem invalid_iff : step R f s = .invalid ↔ f s = .invalid := by
  cases h : f s <;> simp [step,h]

theorem output_iff (hR : 0 < R) {w : Vec n} :
    step R f s = .output w ↔ f s = .output (R • w) := by
  cases h : f s <;> simp [step,h,mul_iff hR]

theorem trace_iff (hR : 0 < R) :
    Trace (step R f) s W C t i j ↔
      Trace f s (fun k => R • W k) (scaleCut R ∘ C) t i j := by
  constructor
  · intro ht
    induction ht with
    | empty => exact .empty
    | scalar _ h ih => exact ih.scalar (scalar_iff.mp h)
    | @ask t k a b _ h ih =>
      cases he : f t <;> simp only [step,he,reduceCtorEq,Action.ask.injEq] at h
      obtain ⟨hw,rfl⟩ := h
      rw [(mul_iff hR _ _).mp hw] at he
      exact ih.ask he
  · intro ht
    induction ht with
    | empty => exact .empty
    | scalar _ h ih => exact ih.scalar (scalar_iff.mpr h)
    | @ask t k a b _ h ih =>
      exact ih.ask (k := fun o => k (o.map (scaleCut R)))
        (by simp only [step,h,inv_smul_smul₀ hR.ne'])

theorem finished_iff (hR : 0 < R) :
    Finished (step R f) s m q W C l ↔
      Finished f s m q (fun i => R • W i) (scaleCut R ∘ C) l := by
  simp only [Finished,trace_iff hR,negative_iff,invalid_iff,output_iff hR]

end Feasibility.Survivors.Trial.ScaleBox
