import Feasibility.Determinant
import Feasibility.Smooth

/-!
# Lifted endpoint and smooth accuracy

Here the spatial block and the level coordinate have different ridges.
The final theorem uses the actual determinant and quadratic penalty at the
comparison point. Progress and comparison of the potential itself are
still hypotheses on the run.
-/

noncomputable section
namespace Feasibility.Determinant

open Matrix
open scoped Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
variable {lam U L D K C m α δ A n : ℝ}

def liftedRidge (lam U : ℝ) : d ⊕ Unit → ℝ :=
  Sum.elim (fun _ => lam) (fun _ => 1 / U ^ 2)

def liftedRows (s : ι → ℝ) (G : ι → EuclideanSpace ℝ d) : Matrix ι (d ⊕ Unit) ℝ :=
  Matrix.of (fun i => Sum.elim (fun j => -(G i j / s i)) (fun _ => 1 / s i))

def liftedLog (lam U : ℝ) (s : ι → ℝ) (G : ι → EuclideanSpace ℝ d) : ℝ :=
  Real.log ((gram (liftedRidge lam U) (liftedRows s G)).det /
    (diagonal (liftedRidge (d := d) lam U)).det)

/-- A bound with the spatial trace and the scalar entry, rather than a
single trace in the lifted dimension. -/
theorem lifted_bound (s : ι → ℝ) (G : ι → EuclideanSpace ℝ d)
    (hn : 0 < (Fintype.card d : ℝ)) (hlam : 0 < lam) (hU : 0 < U) :
    liftedLog lam U s G ≤
      (Fintype.card d : ℝ) * Real.log (1 + (∑ i, ‖G i‖ ^ 2 / (s i ^ 2 * lam)) /
        (Fintype.card d : ℝ)) + Real.log (1 + ∑ i, U ^ 2 / s i ^ 2) := by
  let w := 1 + (∑ i, ‖G i‖ ^ 2 / (s i ^ 2 * lam)) / (Fintype.card d : ℝ)
  let t := 1 + ∑ i, U ^ 2 / s i ^ 2
  let u : d ⊕ Unit → ℝ := Sum.elim (fun _ => w) (fun _ => t)
  have ht : 0 < t := by unfold t; positivity
  have hw : 0 < w := by unfold w; positivity
  have hl (j : d ⊕ Unit) : 0 < liftedRidge lam U j := by
    cases j
    · exact hlam
    · exact show 0 < 1 / U ^ 2 by positivity
  have hu (j : d ⊕ Unit) : 0 < u j := by
    cases j
    · exact hw
    · exact ht
  have hscalar : (1 + (∑ i, (1 / s i) ^ 2) / (1 / U ^ 2)) / t = 1 := by
    apply (div_eq_iff ht.ne').mpr
    rw [one_mul]
    unfold t
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow, one_pow, div_div_div_comm, div_one, one_div, inv_div]
  have hs : (∑ j, (1 + (∑ i, (liftedRows s G i j)^2) / liftedRidge lam U j) / u j)
      ≤ (Fintype.card (d ⊕ Unit) : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp only [liftedRows, of_apply, liftedRidge, u, Sum.elim_inl, Sum.elim_inr, neg_sq,
      Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one, Fintype.sum_unique, hscalar]
    exact le_of_eq (congrArg (fun x : ℝ => x + 1) (spatial_sum s G hn hlam))
  have h := gram_bound (liftedRows s G) hl hu hs
  rw [Fintype.sum_sum_type] at h
  simpa only [u, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_unit, Nat.cast_one, one_mul, Fintype.sum_unique] using h

/-- Control both terms of the lifted quadratic from the starting distance,
the quadratic upper model at the minimizer and the chosen scale. -/
theorem lifted_quadratic {r F f₀ : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hL : 0 < L) (hδ : 0 < δ)
    (hK : 1 ≤ K) (hK2 : K ^ 2 = U / δ) (hU : U = L * D ^ 2)
    (hm : m = n * K / (n + K)) (hA : A = m * δ)
    (hr : 0 ≤ r) (hrD : r ≤ D) (hmin : f₀ ≤ F)
    (hupper : F ≤ f₀ + L / 2 * r ^ 2) :
    (lam * r ^ 2 + (f₀ + δ/2 - (F + A)) ^ 2 / U ^ 2) / 2 ≤ lam * D ^ 2 / 2 + 2 := by
  have hKp : 0 < K := by linarith
  have hU' : K ^ 2 * δ = U := (eq_div_iff hδ.ne').mp hK2
  have hUp : 0 < U := by rw [← hU']; positivity
  have hδU : δ ≤ U := by
    rw [← hU']
    exact le_mul_of_one_le_left hδ.le (one_le_pow₀ hK)
  have hA0 : 0 < A := by rw [hA, hm]; positivity
  have hAU : A ≤ U := by
    rw [hA, ← hU']
    apply mul_le_mul_of_nonneg_right _ hδ.le
    refine le_trans (b := K) ?_ (by nlinarith)
    rw [hm]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hr2 := pow_le_pow_left₀ hr hrD 2
  have hF : F - f₀ ≤ U / 2 := by
    rw [hU]
    linarith only [hupper, mul_le_mul_of_nonneg_left hr2 hL.le]
  have hx : |f₀ + δ/2 - (F + A)| ≤ 2 * U := by
    rw [abs_le]
    constructor <;> linarith
  have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx2
  have hy : (f₀ + δ/2 - (F + A)) ^ 2 / U ^ 2 ≤ 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hx2])
  linarith only [hy, mul_le_mul_of_nonneg_left hr2 hlam.le]

/-- Accuracy for a smooth history with the matrix-valued endpoint
comparison. This specializes the abstract run to the Euclidean space
whose dimension supplies the profile. The endpoint assumption has
neither a trace estimate nor a bound on either quadratic term. -/
theorem accuracy_of_matrix_run
    {f : EuclideanSpace ℝ d → ℝ} {x : EuclideanSpace ℝ d} {N : ℕ}
    (Y : ℕ → EuclideanSpace ℝ d) (B P : ℕ → ℝ)
    (s : ι → ℝ) (G : ι → EuclideanSpace ℝ d)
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
    (hrows : ∀ i, Smooth.Retained f L A δ x (G i) (s i))
    (hend : f x + δ < B N →
      let h := B N - (f x + δ/2)
      P N ≤ (lam * ‖Y 0 - x‖ ^ 2 + (f x + δ/2 - (B 0 + A)) ^ 2 / U ^ 2) / 2 +
        Real.log (U/h) + A/h + liftedLog lam U s G / 2 + 1)
    (hcount : 100*C/α * (1 + n*Real.log (1+K/n)) ≤ N) :
    f (Y N) - f x ≤ δ := by
  have hn : 0 < n := by linarith
  have hKp : 0 < K := by linarith
  have hC : 0 < C := by linarith
  have hUpos : 0 < U := by rw [← (eq_div_iff hδ.ne').mp hK2]; positivity
  have hlampos : 0 < lam := by rw [hlam, hA, hm]; positivity
  have hq := lifted_quadratic hn hlampos hL hδ hK hK2 hU hm hA (norm_nonneg _) hrD
    ((hmin (Y 0)).trans hstart.le) (hstart.ge.trans (hupper (Y 0)))
  have ht := lifted_bound s G (hd ▸ hn) hlampos hUpos
  rw [← hd] at ht
  refine Smooth.accuracy_of_run Y B P s G hδ hL hn1 hKp hC1 hT hm hα hU hK2 hA
    hlam hf hstart.le hP hsteps hgains hrows ?_ hcount
  intro hbad
  have he := hend hbad
  dsimp only at he ⊢
  linarith only [he, hq, ht]

end Feasibility.Determinant
