import Feasibility.GridSystem
import Feasibility.BlockCubeCounts

/-!
# The fixed-map reduction for a finite family of polynomial descriptions

The only data needed about unsuccessful requests are the branch
description bounds, the common equations and their realizations by the
paths. The probability laws, scales, grids and all volume bounds are
constructed here or in the imported results.
-/
noncomputable section
namespace Feasibility.BlockWitness
open Set Real Filter Survivors Cube
variable {d n r h p c B D C k q L : ℕ} {ℓ : ℝ} {S : Type*}
  {Good : MatrixDraw d → S → Prop}

def Paths (s : System d (r+1) h p c B D) (L : ℕ) (ℓ : ℝ)
    (Good : MatrixDraw d → S → Prop) :=
  ∀ u a, ¬ Good u a → ∃ P : Fin L → Set (NoisyDraw d),
    (∀ w, ∃ j, w ∈ P j) ∧
    ∀ j w, w ∈ repeated (P j) (r+1) → Separated (samples noisyVector (r+1) w) (sep ℓ) →
    Nonempty (TrialLift (Vec p) s.relation (matrix u) (samples noisyVector (r+1) w)
      (exp (-ℓ/4)))

structure Bounds (s : System d (r+1) h p c B D) (C L q : ℕ) (ℓ : ℝ) : Prop where
  labels : 0 < L
  paths : L ≤ Fintype.card (Pattern d q C ℓ)
  parameters : h ≤ C*(2*d*q+d)
  descriptions : 0 < B
  count : B ≤ Fintype.card (Description d C)
  size : System.varCount d (r+1) h p c ≤ C*d^2*(q+1)
  degree : 2*D+1 ≤ C

def dimFree (d m h : ℕ) := d^2 + d*m + h + m - m^2

theorem dimFree_eq {d m : ℕ} (hd : d = 2*m) (h : ℕ) :
    dimFree d m h + m^2 = d^2 + d*m + h + m := by
  apply Nat.sub_add_cancel
  subst d
  nlinarith

theorem polynomial_inputs (s : System d (r+1) h p c B D) (hC : 0 < C)
    (hn : cutoff (allowance C) ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hr : r+1 = n/4) (hd : d = 2*(r+1))
    (hsize : Bounds s C L (calls d ℓ (rate (allowance C))) ℓ)
    (hp : Paths s L ℓ Good) :
    Nonempty (Facts (Vec p) ℓ (dimFree d (r+1) h) Good
      (System.capacity d (r+1) h p c B D (dimFree d (r+1) h) (exp (-ℓ/8))) s.relation) := by
  have hh : (192:ℝ) ≤ n := by
    have hA := allowance_one hC
    linarith only [cutoff_le hA,hn,one_le_pow₀ hA (n:=2)]
  have hn' : 192 ≤ n := by exact_mod_cast hh
  have hnd : (n:ℝ)/4 ≤ d := by
    have h : (n:ℝ) ≤ 4*d := by exact_mod_cast (show n ≤ 4*d by omega)
    linarith
  obtain ⟨_,_,hprec,hshared,hpath,hbudget⟩ :=
    finite_regime hC hn hnd (by omega) hl rfl hsize.labels hsize.paths hsize.parameters
      hsize.descriptions hsize.count hsize.size hsize.degree
  obtain ⟨f,g,ha,hg⟩ := s.covering (exp_pos (-ℓ/8)) hd (dimFree_eq hd h)
  refine ⟨{
    dim := hd
    large := by omega
    shared := hshared
    dimension := dimFree_eq hd h
    precision := hprec
    labels := L
    positiveLabels := hsize.labels
    pathCount := hpath
    paths := ?_
    fiber := f
    grid := g
    approximation := ha
    cover := hg
    descriptions := B
    degreeFactor := 2*D+1
    numVars := System.varCount d (r+1) h p c
    descPos := hsize.descriptions
    degreePos := Nat.succ_pos _
    complexity := hbudget
    cells := le_rfl
  }⟩
  intro u a hbad
  obtain ⟨P,hall,hP⟩ := hp u a hbad
  have hfull : ⋃ j, P j = univ := eq_univ_of_forall (fun w => mem_iUnion.mpr (hall w))
  exact ⟨P,by simp [hfull],hP⟩

/-- One choice of matrix works for every starting state. -/
theorem uniform_matrix (s : System d (r+1) h p c B D) (hC : 0 < C)
    (hn : cutoff (allowance C) ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hr : r+1 = n/4) (hd : d = 2*(r+1))
    (hsize : Bounds s C L (calls d ℓ (rate (allowance C))) ℓ)
    (hp : Paths s L ℓ Good) :
    ∃ u, ∀ a, Good u a := by
  obtain ⟨F⟩ := polynomial_inputs s hC hn hl hr hd hsize hp
  exact F.uniform

end Feasibility.BlockWitness
