import Feasibility.EfficientBudget
import Feasibility.FreeSmooth
import Feasibility.ControllerOnline

/-!
# Centered initialization and final comparison for the lifted controller

The auxiliary coordinate is translated by the initial objective plus A.
The cap is stored as a slack, with outward sign fixed by capNormal.
-/

noncomputable section
namespace Feasibility.Efficient.Lift
open Matrix Endpoint Progress Determinant Edits Edits.Controller
open Free (V unpack)
open Free.Lift (dir cap_dot)
open scoped Matrix ComplexOrder RealInnerProductSpace

variable {d : Type} [Fintype d] [DecidableEq d] {lam U A L δ E F D K n : ℝ}

def init (d : Type) (hU : 0 < U) (A : ℝ) : State (d ⊕ Unit) (Fin 0) where
  X := Sum.elim (fun _ => 0) (fun _ => -U-A)
  z := capNormal
  a := 0
  T := 0
  h := U
  ρ := 0
  r := 0
  s := 0
  hpos := hU
  shift := fun i => Fin.elim0 i
  reference := fun i => Fin.elim0 i
  slack := fun i => Fin.elim0 i

omit [DecidableEq d] [Fintype d] in
theorem ridge_pos (hl : 0 < lam) (hU : 0 < U) (i : d ⊕ Unit) :
    0 < liftedRidge lam U i := by
  cases i
  · exact hl
  · exact show 0 < 1 / U^2 by positivity

theorem init_center (hU : 0 < U) (A lam : ℝ) :
    (init d hU A).Centered (liftedRidge lam U) 0 A := by
  have hz : slackRows (0 : Matrix (Fin 0) (d ⊕ Unit) ℝ) 0 = 0 := Subsingleton.elim _ _
  have he : diagonal (liftedRidge lam U) *ᵥ (init d hU A).X =
      ((1 + A/U) / U) • (capNormal : d ⊕ Unit → ℝ) := by
    ext j
    cases j with
    | inl j => simp [mulVec_diagonal,init,capNormal]
    | inr j =>
      simp only [mulVec_diagonal,init,capNormal,liftedRidge,Pi.smul_apply,
        smul_eq_mul,Sum.elim_inr]
      field_simp
      ring
  unfold State.Centered
  simp only [gradient,he]
  simp [init,hz,sq_nonneg]

def initial (hU : 0 < U) (A lam : ℝ) : Board (liftedRidge (d:=d) lam U) A where
  p := 0
  S := init d hU A
  N := 0
  center := init_center hU A lam
  space := by
    have hb : 0 < β := by norm_num [β,w,c]
    simp only [Nat.cast_zero, zero_mul]
    positivity

omit [DecidableEq d] in
theorem init_cap (hU : 0 < U) (A : ℝ) (p : (d ⊕ Unit) → ℝ) :
    (init d hU A).capAt p = -A - p (.inr ()) := by
  unfold State.capAt
  rw [show (init d hU A).z = capNormal from rfl,cap_dot]
  change U + -(p (.inr ()) - (-U-A)) = _
  ring

def spatialNormal (a : (d ⊕ Unit) → ℝ) : V d := unpack (fun i => -a (.inl i))

omit [DecidableEq d] [Fintype d] in
theorem normal_dir (g : V d) : spatialNormal (dir g) = g := by
  ext i
  exact neg_neg _

omit [DecidableEq d] [Fintype d] in
theorem dir_normal (a : (d ⊕ Unit) → ℝ) (ha : a (.inr ()) = 1) :
    a = dir (spatialNormal a) := by
  ext i
  cases i with
  | inl i => exact (neg_neg _).symm
  | inr i => cases i; exact ha

def width (A L δ : ℝ) (a : (d ⊕ Unit) → ℝ) :=
  δ/2 + ‖spatialNormal a‖ * Real.sqrt (A/L)

theorem init_valid (hl : 0 < lam) (hU : 0 < U) (hA : 0 ≤ A)
    (v : (d ⊕ Unit) → ℝ) (L δ : ℝ) :
    Valid (ridge_pos hl hU) U hA v (width A L δ) none 0 (initial hU A lam) := by
  refine ⟨.start (init d hU A) 0 (init_center hU A lam) ?_ ?_,
    ⟨fun i => Fin.elim0 i,fun t ht => by contradiction⟩,le_rfl⟩
  · have hz : slackRows (0 : Matrix (Fin 0) (d ⊕ Unit) ℝ) 0 = 0 := Subsingleton.elim _ _
    have hd : (diagonal (liftedRidge (d := d) lam U)).det ≠ 0 :=
      (PosDef.diagonal (ridge_pos hl hU)).det_pos.ne'
    have hq : 0 ≤ ridgeSq (liftedRidge lam U) (init d hU A).X :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ridge_pos hl hU i).le (sq_nonneg _)
    simp only [init] at hq
    simp [init,State.value,potential,volume,hz,gram,hd,cap,hU.ne']
    positivity
  · simp [init,State.affineAt]

theorem ceiling (o x : V d) (b : ℝ) (hlam : 0 < lam) (hU : 0 < U) (hA : 0 ≤ A)
    {B : Board (liftedRidge (d:=d) lam U) A}
    (hv : Valid (ridge_pos hlam hU) U hA (target o x (b+δ/2-E))
      (width A L δ) none (cutoffSteps n K) B)
    (hrows : ∀ i, B.N i (.inr ()) = 1)
    (hcap : ∀ p, B.S.capAt p = F-E-p (.inr ()))
    (hd : n = Fintype.card d) (hδ : 0 < δ) (hL : 0 < L) (hn : 1 ≤ n) (hK : 0 < K)
    (hu : U = L*D^2) (hK2 : K^2 = U/δ) (ha : A = (n*K/(n+K))*δ)
    (hl : lam = scale / (D^2/n + A/L))
    (hq : (lam * ‖o-x‖^2 + (b+δ/2-E)^2 / U^2)/2 ≤ lam * D^2/2 + 2) :
    F ≤ b + δ := by
  by_contra! hbad
  let v := target o x (b+δ/2-E)
  let G := fun i => spatialNormal (B.N i)
  let t := B.S.slackAt B.N v
  have he : B.N = liftedNormals G := funext fun i => dir_normal _ (hrows i)
  have hh : δ/2 ≤ B.S.capAt v := by
    rw [hcap]
    change δ/2 ≤ F-E-(b+δ/2-E)
    linarith
  have hslack (i) : δ/2 + ‖G i‖ * Real.sqrt (A/L) ≤ t i :=
    (le_add_of_nonneg_left (B.S.shift i).le).trans (hv.extra.margin i)
  have h := hv.run.comparison hU (lt_of_lt_of_le (by positivity) hh)
  have he' : slackRows B.N t = liftedRows t G := by rw [he,lifted_slacks]
  rw [he',volume,cap,ridge_target] at h
  have hn' : 0 < (Fintype.card d : ℝ) := by rw [← hd]; linarith
  have ht := lifted_bound t G hn' hlam hU
  rw [← hd,liftedLog] at ht
  have herr : 4*ξ^2/c ≤ 1 := by norm_num [ξ,c]
  have hc : (Fintype.card (Fin B.p):ℝ) ≤ cutoffSteps n K := by
    rw [Fintype.card_fin]
    exact Nat.cast_le.mpr hv.count
  apply not_lt_of_ge (cutoff_ge hn hK.le)
  apply Smooth.comparison_cutoff t G hδ hL hn hK scale_ge hc rfl gain_scale hu hK2 ha hl hh hslack
  linarith only [h,ht,hq,herr]

end Feasibility.Efficient.Lift
