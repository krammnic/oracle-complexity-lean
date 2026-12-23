import Feasibility.DeterminantSmooth
import Feasibility.DeterminantState

/-!
# Smooth accuracy from the terminal center

The comparison determinant, the two diagonal charges, and all endpoint
estimates are consequences here. The algorithmic hypotheses are candidate
updates, valid retained smooth cuts, a consistent centered terminal state,
valid deleted tangents, and progress during the run.
-/

noncomputable section
namespace Feasibility.Endpoint

open Determinant Matrix
open scoped Matrix RealInnerProductSpace

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {lam U L D K C m α δ A n : ℝ}

def liftedNormals (G : ι → EuclideanSpace ℝ d) : Matrix ι (d ⊕ Unit) ℝ :=
  Matrix.of (fun i => Sum.elim (fun j => -G i j) (fun _ => 1))

omit [Fintype d] [Fintype ι] [DecidableEq d] in
theorem lifted_slacks (G : ι → EuclideanSpace ℝ d) (s : ι → ℝ) :
    slackRows (liftedNormals G) s = liftedRows s G := by
  ext i j
  cases j <;> simp [slackRows, liftedNormals, liftedRows, neg_div]

def target (y x : EuclideanSpace ℝ d) (b : ℝ) : d ⊕ Unit → ℝ :=
  Sum.elim (fun j => (x - y) j) (fun _ => b)

omit [DecidableEq d] in
theorem ridge_target (y x : EuclideanSpace ℝ d) (b lam U : ℝ) :
    ridgeSq (liftedRidge lam U) (target y x b) = lam * ‖y - x‖^2 + b^2 / U^2 := by
  rw [ridgeSq, Fintype.sum_sum_type, norm_sub_rev y x]
  simp only [liftedRidge, target, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  ring

def capNormal : d ⊕ Unit → ℝ :=
  Sum.elim (fun _ => 0) (fun _ => -1)

omit [DecidableEq d] [Fintype ι] in
theorem cap_target (S : State (d ⊕ Unit) ι) (y x : EuclideanSpace ℝ d) (b B F : ℝ)
    (hz : S.z = capNormal) (hh : S.h = B - (F + S.X (Sum.inr ()))) :
    S.capAt (target y x (b - F)) = B - b := by
  rw [State.capAt, hz, hh, dotProduct, Fintype.sum_sum_type]
  simp only [capNormal, target, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    Pi.sub_apply, zero_mul, Finset.sum_const_zero]
  change B - (F + S.X (Sum.inr ())) + (0 + -1 * (b - F - S.X (Sum.inr ()))) = _
  ring

/-- Each retained row carries its own insertion shift. -/
def Saved (f : EuclideanSpace ℝ d → ℝ) (L A δ : ℝ) (x g : EuclideanSpace ℝ d) (ρ t : ℝ) : Prop :=
  ∃ (q y z : EuclideanSpace ℝ d) (F b h θ : ℝ), 0 < h ∧ θ = h/(h + A) ∧ h = F - b ∧
    q = (1-θ) • y + θ • z ∧ f y ≤ F ∧ (∀ u, f q + ⟪g, u - q⟫ ≤ f u) ∧
    F - f q + ‖g‖ ^ 2 / (2*L) < θ * h / 2 ∧
    t = ρ + ⟪g, z - x⟫ + (f x + δ/2 - b)

omit [DecidableEq d] in
theorem Saved.bounds {f : EuclideanSpace ℝ d → ℝ} {x g : EuclideanSpace ℝ d} {ρ t : ℝ}
    (h : Saved f L A δ x g ρ t) (hρ : 0 < ρ) (hL : 0 < L) (hA : 0 ≤ A) (hδ : 0 < δ) :
    Smooth.Retained f L A δ x g t ∧ ρ ≤ t := by
  obtain ⟨q,y,z,F,b,s,θ,hs,hθ,hb,hq,hy,hl,hcut,ht⟩ := h
  refine ⟨⟨q,y,z,F,b,s,θ,ρ,hs,hθ,hb,hq,hy,hl,hcut,hρ.le,ht⟩, ?_⟩
  have H := Smooth.insertion_margin (x := x) (δ := δ) hL hs hA hθ hb hq hy hl hcut
  linarith only [H,ht,hδ,show 0 ≤ ‖g‖ * Real.sqrt (A/L) by positivity]

/-- Comparison is deduced from centering, not supplied by the run.
The final affine term condition can be proved from the archived tangent
records by State.affine_nonpos. The positions in S are relative to the
lifted origin (Y 0, B 0 + A). -/
theorem accuracy_of_centered_run
    {f : EuclideanSpace ℝ d → ℝ} {x : EuclideanSpace ℝ d} {N : ℕ}
    (Y : ℕ → EuclideanSpace ℝ d) (B P : ℕ → ℝ)
    (G : ι → EuclideanSpace ℝ d) (S : State (d ⊕ Unit) ι)
    (hd : n = Fintype.card d) (hδ : 0 < δ) (hL : 0 < L)
    (hn1 : 1 ≤ n) (hK : 1 ≤ K) (hC1 : 1 ≤ C)
    (hT : Fintype.card ι ≤ N) (hm : m = n*K/(n+K))
    (hα : α = 10/C) (hU : U = L*D^2) (hK2 : K^2 = U/δ)
    (hA : A = m*δ) (hlam : lam = C / (D^2/n + A/L))
    (hf : ConvexOn ℝ Set.univ f) (hstart : f (Y 0) = B 0) (hP : 0 ≤ P 0)
    (hrD : ‖Y 0 - x‖ ≤ D) (hmin : ∀ z, f x ≤ f z)
    (hupper : ∀ z, f z ≤ f x + L / 2 * ‖z - x‖ ^ 2)
    (hsteps : ∀ i < N, Smooth.CandidateStep f L (Y i) (B i) (Y (i+1)) (B (i+1)))
    (hgains : ∀ i < N, P i + α ≤ P (i+1))
    (hrows : ∀ i, Saved f L A δ x (G i) (S.ρ i)
      (S.slackAt (liftedNormals G) (target (Y 0) x (f x + δ/2 - (B 0 + A))) i))
    (hvalue : P N = S.value (liftedRidge lam U) (liftedNormals G) U A)
    (hz : S.z = capNormal) (hh : S.h = B N - (B 0 + A + S.X (Sum.inr ())))
    (hcenter : S.Centered (liftedRidge lam U) (liftedNormals G) A)
    (ha : S.affineAt (target (Y 0) x (f x + δ/2 - (B 0 + A))) ≤ 0)
    (hcount : 100*C/α * (1 + n*Real.log (1+K/n)) ≤ N) :
    f (Y N) - f x ≤ δ := by
  have hn : 0 < n := by linarith
  have hKp : 0 < K := by linarith
  have hC : 0 < C := by linarith
  have hUpos : 0 < U := by rw [← (eq_div_iff hδ.ne').mp hK2]; positivity
  have hAp : 0 ≤ A := by rw [hA, hm]; positivity
  have hlampos : 0 < lam := by rw [hlam, hA, hm]; positivity
  have hl (j : d ⊕ Unit) : 0 < liftedRidge lam U j := by
    cases j
    · exact hlampos
    · exact show 0 < 1 / U ^ 2 by positivity
  have hr (i : ι) := (hrows i).bounds (S.shift i) hL hAp hδ
  refine accuracy_of_matrix_run Y B P _ G hd hδ hL hn1 hK hC1 hT hm hα hU hK2 hA hlam
    hf hstart hP hrD hmin hupper hsteps hgains (fun i => (hr i).1) ?_ hcount
  intro hbad
  have he := cap_target S (Y 0) x (f x + δ/2) (B N) (B 0+A) hz hh
  have H := S.comparison_one hl hUpos hAp hcenter _ (fun i => (hr i).2)
    (by rw [he]; linarith only [hbad,hδ]) ha
  rw [← hvalue, ridge_target, he, lifted_slacks, cap] at H
  dsimp only
  rw [add_assoc _ (Real.log _)]
  exact H

end Feasibility.Endpoint
