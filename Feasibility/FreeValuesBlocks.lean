import Feasibility.FreeValues

/-! # Geometric restarts of the value-only method -/
noncomputable section
namespace Feasibility.Free.Values
open Reductions Profile
open scoped RealInnerProductSpace
variable {d : Type} [Fintype d] [DecidableEq d]
variable {L δ D K n μ q R : ℝ} {x : V d} {f : V d → ℝ} {G : V d → V d}

def radius (D : ℝ) (i : ℕ) := D / 2^i

def block (f : V d → ℝ) (o : V d) (R L μ : ℝ) :=
  plain f o R L (μ*R^2/8)

def blocks (f : V d → ℝ) (o : V d) (D L μ : ℝ) : ℕ → V d × ℕ
  | 0 => (o,0)
  | i+1 =>
    let p := blocks f o D L μ i
    let r := block f p.1 (radius D i) L μ
    (r.1,p.2+r.2)

theorem blocks_access (o : V d) (D L μ : ℝ) (m : ℕ) :
    Can d (fun f => blocks f o D L μ m) := by
  induction m with
  | zero => exact Access.done o
  | succ i ih =>
    exact ih.bind (f := fun z f => block f z (radius D i) L μ)
      (fun z => plain_access _ _ _ _)

theorem block_ratio (hR : 0 < R) (hL : 0 < L) (hμ : 0 < μ)
    (hq : 1 ≤ q) (he : q^2 = L/μ) :
    1+R*Real.sqrt (L/(μ*R^2/8)) ≤ (Iteration.budget (4*q):ℝ) := by
  have hh : (R*Real.sqrt (L/(μ*R^2/8)))^2 = 8*q^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),he]
    field_simp; ring
  have H : R*Real.sqrt (L/(μ*R^2/8)) ≤ 3*q := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [hh]
    nlinarith only [sq_nonneg q]
  linarith only [Iteration.budget_gt (4*q),hq,H]

theorem block_bound (hf : ∀ z, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hc : ConvexOn ℝ Set.univ (fun z => f z - μ/2 * ‖z‖^2))
    (hg : ∀ z y, ‖G z - G y‖ ≤ L*‖z-y‖)
    (hn : 1 ≤ (Fintype.card d:ℝ)) (hL : 0 < L) (hμ : 0 < μ)
    (hq : 1 ≤ q) (he : q^2 = L/μ)
    (hmin : ∀ z, f x ≤ f z) (o : V d) (hR : 0 < R) (ho : ‖o-x‖ ≤ R) :
    let p := block f o R L μ
    f p.1 - f x ≤ μ*R^2/8 ∧ ‖p.1-x‖ ≤ R/2 ∧
    (p.2:ℝ) ≤ scale (Fintype.card d) * Iteration.budget (4*q) := by
  have hn' : 0 < (Fintype.card d:ℝ) := by linarith
  have hδ : 0 < μ*R^2/8 := by positivity
  obtain ⟨hb,ht⟩ := smooth hf (Acceleration.convex_of_shift hc hμ) hg hn hL.le hδ hmin o ho
  refine ⟨hb,?_,ht.trans ?_⟩
  · have H := Restart.growth hc (Set.mem_univ (block f o R L μ).1) (Set.mem_univ x)
      (fun y _ => hmin y)
    refine le_of_sq_le_sq ?_ (by positivity)
    apply le_of_mul_le_mul_left _ hμ
    have HH := H.trans hb
    linarith only [HH]
  · apply mul_le_mul_of_nonneg_left _ (scale_pos hn').le
    have ht' := (sandwich hn' (by positivity : 0 ≤ R*Real.sqrt (L/(μ*R^2/8)))).2
    exact (add_le_add_left ht' _).trans (block_ratio hR hL hμ hq he)

theorem radius_next (D : ℝ) (i : ℕ) : radius D (i+1) = radius D i /2 := by
  rw [radius,radius,pow_succ,div_div]

theorem radius_sq (D : ℝ) (i : ℕ) : (4:ℝ)^i * radius D i ^ 2 = D^2 := by
  induction i with
  | zero => simp [radius]
  | succ i ih => rw [radius_next,pow_succ]; linarith only [ih]

theorem blocks_bound (hf : ∀ z, HasFDerivAt f (innerSL ℝ (G z)) z)
    (hc : ConvexOn ℝ Set.univ (fun z => f z - μ/2 * ‖z‖^2))
    (hg : ∀ z y, ‖G z - G y‖ ≤ L*‖z-y‖)
    (hn : 1 ≤ (Fintype.card d:ℝ)) (hL : 0 < L) (hμ : 0 < μ)
    (hq : 1 ≤ q) (he : q^2 = L/μ)
    (hmin : ∀ z, f x ≤ f z) (o : V d) (hD : 0 < D) (ho : ‖o-x‖ ≤ D) (i : ℕ) :
    let p := blocks f o D L μ i
    ‖p.1-x‖ ≤ radius D i ∧
      (p.2:ℝ) ≤ scale (Fintype.card d)*((i:ℝ)*Iteration.budget (4*q)) ∧
      (0 < i → 4^i * (f p.1 - f x) ≤ μ/2*D^2) := by
  induction i with
  | zero => simpa [blocks,radius] using ho
  | succ i ih =>
    obtain ⟨ha,hb,_⟩ := ih
    obtain ⟨hc',hd,ht⟩ := block_bound hf hc hg hn hL hμ hq he hmin _
      (show 0 < radius D i by unfold radius; positivity) ha
    rw [blocks,radius_next]
    refine ⟨hd,?_,?_⟩
    · dsimp only
      rw [Nat.cast_add,Nat.cast_succ]
      linarith only [hb,ht]
    · intro _
      dsimp only
      rw [pow_succ]
      have h := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ (4:ℝ)^i)
      have h' := congrArg (fun t : ℝ => μ*t) (radius_sq D i)
      dsimp only at h'
      linarith only [h,h']

end Feasibility.Free.Values
