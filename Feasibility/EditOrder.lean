import Feasibility.EditHistory

/-! # Invariance under reindexing active rows -/

noncomputable section
namespace Feasibility.Edits
open Matrix Determinant Progress Endpoint Center
open scoped Matrix ComplexOrder

variable {d ι κ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]
    {l : d → ℝ} {M : Matrix d d ℝ} {U A : ℝ} {v : d → ℝ} {n : ℕ}

def reRows (e : κ ≃ ι) (N : Matrix ι d ℝ) : Matrix κ d ℝ := Matrix.of (N ∘ e)

def reState (e : κ ≃ ι) (S : State d ι) : State d κ where
  X := S.X
  z := S.z
  a := S.a
  T := S.T
  h := S.h
  ρ := S.ρ ∘ e
  r := S.r ∘ e
  s := S.s ∘ e
  hpos := S.hpos
  shift := fun i => S.shift (e i)
  reference := fun i => S.reference (e i)
  slack := fun i => S.slack (e i)

omit [Fintype d] in
theorem reGram (e : κ ≃ ι) (N : Matrix ι d ℝ) (l : d → ℝ) :
    gram l (reRows e N) = gram l N := by
  ext i j
  rw [gram,gram,Matrix.add_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  exact congrArg (_ + ·) (e.sum_comp fun k => N k i * N k j)

omit [Fintype d] in
theorem reMetric (e : κ ≃ ι) (N : Matrix ι d ℝ) (l z : d → ℝ) (s : ι → ℝ) (A h : ℝ) :
    metric l (reRows e N) (s ∘ e) z A h = metric l N s z A h := by
  let f := Equiv.sumCongr e (Equiv.refl Unit)
  have he : augmented (reRows e N) (s ∘ e) z A h = reRows f (augmented N s z A h) := by
    ext i j
    cases i <;> rfl
  rw [metric,he,reGram,metric]

theorem reScore (e : κ ≃ ι) (N : Matrix ι d ℝ) (l : d → ℝ) (i : κ) :
    score l (reRows e N) i = score l N (e i) := by
  rw [score_eq_quad,reGram,score_eq_quad]
  rfl

theorem reGrad (e : κ ≃ ι) (N : Matrix ι d ℝ) (l u z a : d → ℝ) (r s : ι → ℝ) (A h : ℝ) :
    gradient l u z a (reRows e N) (r ∘ e) (s ∘ e) A h = gradient l u z a N r s A h := by
  rw [gradient,gradient]
  congr 1
  funext j
  change (_ ⬝ᵥ (fun i => coeff (score l (reRows e (slackRows N r)) i) (r (e i)) (s (e i)))) = _
  simp_rw [reScore]
  exact e.sum_comp fun i => slackRows N s i j * coeff (score l (slackRows N r) i) (r i) (s i)

theorem reValue (e : κ ≃ ι) (S : State d ι) (N : Matrix ι d ℝ) (l : d → ℝ) (U A : ℝ) :
    (reState e S).value l (reRows e N) U A = S.value l N U A := by
  have he : slackRows (reRows e N) (reState e S).r = reRows e (slackRows N S.r) := rfl
  rw [State.value,State.value,potential,potential,he,volume,volume,reGram,Fintype.card_congr e]
  simp_rw [reScore]
  have H := e.sum_comp fun i => Endpoint.row (score l (slackRows N S.r) i) (S.ρ i) (S.r i) (S.s i)
  unfold reState
  simp only [Function.comp_apply]
  rw [H]

theorem Bound.reorder {S : State d ι} {N : Matrix ι d ℝ} (H : Bound l U A v n S N)
    (e : κ ≃ ι) : Bound l U A v n (reState e S) (reRows e N) := by
  refine ⟨⟨fun i => H.rows (e i),H.affine⟩,?_,by rw [reValue]; exact H.progress⟩
  unfold State.Centered reState
  dsimp only
  rw [reGrad,reMetric]
  exact H.center

end Feasibility.Edits
