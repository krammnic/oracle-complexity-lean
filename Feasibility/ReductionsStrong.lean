import Feasibility.ReductionsRestart

/-!
# Branch selection and the last restarted stage

The elementary solver below gives a global linear-in-v query guarantee,
so that it can also supply the starting point for the logarithmic regime.
Only that last stage uses the general comparison and progress hypotheses.
-/

noncomputable section
namespace Feasibility.Reductions.Restart

open Profile Iteration
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {D G δ E μ n v : ℝ} {y : X} {f : X → ℝ} {F : Oracle X}

/-- Public-parameter choice between coincident thresholds and the two
nontrivial regimes. No minimizer or optimal value is an input. -/
def solve (F : Oracle X) (D G μ δ : ℝ) : X × ℕ :=
  if G * D ≤ δ then (0,0)
  else if h : 0 < δ ∧ δ ≤ μ*D^2 then
    phases F D G μ (Nat.find (phases_count h.1 h.2)) δ
  else
    let r := δ/(2*G)
    let s := minimize F D r 0 (budget (D^2/r^2))
    (s.best, s.calls)

def argument (D G μ δ : ℝ) : ℝ := min ((G*D/δ)^2) (G^2/(μ*δ))

theorem active_argument (hμ : 0 < μ) (hδ : 0 < δ) (hsmall : δ ≤ μ*D^2) (G : ℝ) :
    argument D G μ δ = G^2/(μ*δ) := by
  apply min_eq_right
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ G^2*δ)]

theorem inactive_argument (hμ : 0 < μ) (hδ : 0 < δ) (hlarge : μ*D^2 ≤ δ) (G : ℝ) :
    argument D G μ δ = (G*D/δ)^2 := by
  apply min_eq_left
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ G^2*δ)]

/-- Accuracy for all positive targets. This supplies the warm start in
the high-precision regime. -/
theorem solve_spec
    (hF : Exact f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u)
    (hμ : 0 < μ) (hG : 0 < G) (hcond : μ*D ≤ G/2) (hδ : 0 < δ) :
    let p := solve F D G μ δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧ (p.2 : ℝ) ≤ 2 + 76 * argument D G μ δ := by
  have ho : ‖(0 : X)‖ ≤ D := by rw [norm_zero]; exact (norm_nonneg _).trans hy
  by_cases ht : G*D ≤ δ
  · rw [solve, if_pos ht]
    refine ⟨ho, zero_accurate hy hG.le hf ht, ?_⟩
    change ((0:ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    unfold argument
    positivity
  rw [solve, if_neg ht]
  by_cases hr : 0 < δ ∧ δ ≤ μ*D^2
  · rw [dif_pos hr, active_argument hμ hδ hr.2]
    obtain ⟨hlo, hhi⟩ := Nat.find_spec (phases_count hr.1 hr.2)
    obtain ⟨hb, hv, hq⟩ := phases_spec hF hf hy hc hmin hμ hG hcond _ hδ hlo hhi
    exact ⟨hb, hv, hq.trans (le_add_of_nonneg_left (by norm_num))⟩
  · have hlarge := le_of_not_ge (fun h => hr ⟨hδ,h⟩)
    rw [dif_neg hr, inactive_argument hμ hδ hlarge]
    obtain ⟨hb, hball⟩ := near_optimal_ball hy hG hδ (lt_of_not_ge ht) hf
    have hdist : ‖(0 : X) - (1-δ/(2*G)/D) • y‖ ≤ D := by rwa [zero_sub, norm_neg]
    obtain ⟨hbest, hv, hq⟩ := minimize_ball hF (by positivity) hball ho hdist
    refine ⟨hbest, hv, hq.trans ?_⟩
    have he : D^2/(δ/(2*G))^2 = 4*(G*D/δ)^2 := by field_simp; ring
    linarith only [he, sq_nonneg (G*D/δ)]

theorem short_profile
    (hF : Exact f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u)
    (hμ : 0 < μ) (hG : 0 < G) (hcond : μ*D ≤ G/2) (hδ : 0 < δ)
    (hn : 0 < n) (hle : argument D G μ δ ≤ n) :
    let p := solve F D G μ δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧ (p.2 : ℝ) ≤ 2 + 152 * cost n (argument D G μ δ) := by
  obtain ⟨hb,hv,hq⟩ := solve_spec hF hf hy hc hmin hμ hG hcond hδ
  refine ⟨hb,hv,hq.trans ?_⟩
  have h0 : 0 ≤ argument D G μ δ := by unfold argument; positivity
  linarith only [(small hn h0 hle).1]

/-- At the final restart the radius-to-margin ratio can be squared
inside the logarithm at constant cost. -/
theorem final_cost (hn : 1 ≤ n) (hμ : 0 < μ) (hG : 0 < G)
    (hδ : 0 < δ) (hv : v = G^2/(μ*δ)) (hle : n ≤ v) (he : E = G^2/(μ*n)) :
    let r := δ/(2*G)
    cost n ((Real.sqrt (2*E/μ)+r)^2/r^2) ≤ 6 * cost n v := by
  let r := δ/(2*G)
  let a := Real.sqrt (2*E/μ)
  have hn' : 0 < n := by linarith only [hn]
  have hr : 0 < r := by unfold r; positivity
  have hE : 0 < E := by rw [he]; positivity
  have ha : a^2 = 2*E/μ := Real.sq_sqrt (by positivity)
  have hx : (a+r)^2/r^2/n ≤ (2*a^2+2*r^2)/r^2/n := by
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sq_nonneg r)) hn'.le
    linarith only [sq_nonneg (a-r)]
  have heq : (2*a^2+2*r^2)/r^2/n = 2/n + 16*(v/n)^2 := by
    rw [ha, he, hv]
    unfold r
    field_simp
    ring
  rw [heq] at hx
  have ht := (one_le_div hn').mpr hle
  have ht2 : 1 ≤ (v/n)^2 := one_le_pow₀ ht
  have h1 : 2/n ≤ 2 := (div_le_iff₀ hn').mpr (by linarith only [hn])
  have ht0 : 0 ≤ v/n := by linarith only [ht]
  have hh : 1 + (a+r)^2/r^2/n ≤ (1+v/n)^6 := by
    have hh3 : (v/n)^2 ≤ (v/n)^3 := by
      rw [pow_succ (v/n) 2]
      exact le_mul_of_one_le_right (sq_nonneg _) ht
    linarith only [ht, hh3, ht2, h1, hx, show 0 ≤ (v/n)^4 by positivity,
      show 0 ≤ (v/n)^5 by positivity, show 0 ≤ (v/n)^6 by positivity]
  have hlog := Real.log_le_log (by positivity : 0 < 1+(a+r)^2/r^2/n) hh
  rw [Real.log_pow] at hlog
  norm_num at hlog
  change n * Real.log (1 + (a+r)^2/r^2/n) ≤ 6 * (n * Real.log (1+v/n))
  linarith only [mul_le_mul_of_nonneg_left hlog hn'.le]

theorem profile_large (hn : 0 < n) (hle : n ≤ v) : n/2 ≤ cost n v := by
  have hv := hn.trans_le hle
  refine le_trans ?_ (sandwich hn hv.le).1
  apply (le_div_iff₀ (by positivity : 0 < n+v)).mpr
  linarith only [mul_le_mul_of_nonneg_left hle hn.le]

variable {d ι κ : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]
variable {C α : ℝ} {N : ℕ} {o y : EuclideanSpace ℝ d}
variable {F : Oracle (EuclideanSpace ℝ d)} {f : EuclideanSpace ℝ d → ℝ}

/-- The final high-precision stage. The first stages come from the explicit
solver, including whenever the first target needs no calls. The final Run
contributes one slot per edit and, as elsewhere, assumes local progress
and endpoint comparison. The conclusion counts both parts of the cost. -/
theorem finish
    (hF : Exact f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u)
    (hμ : 0 < μ) (hG : 0 < G) (hcond : μ*D ≤ G/2) (hδ : 0 < δ)
    (hsmall : δ ≤ μ*D^2) (hd : (Fintype.card d : ℝ) = n)
    (hn : 1 ≤ n) (hle : n ≤ G^2/(μ*δ)) (he : E = G^2/(μ*n))
    (ho : o = (solve F D G μ E).1)
    (hC : 1 ≤ C) (hα : α = 10 / C)
    (hN : N = budget (600*C/α * (1 + cost n (G^2/(μ*δ)))))
    (R : Run o (Real.sqrt (2*E/μ) + δ/(2*G)) (δ/(2*G)) C α N ι κ)
    (hrows : ∀ i, TaskRow f D (R.q i) (R.a i)) :
    (∃ i, ‖R.q i‖ ≤ D ∧ f (R.q i) - f y ≤ δ) ∧
    ((solve F D G μ E).2 : ℝ) + N ≤
      3 + (152 + 600*C/α) * (1 + cost n (argument D G μ δ)) := by
  have hn' : 0 < n := by linarith only [hn]
  have hD := (norm_nonneg _).trans hy
  have hE : 0 < E := by rw [he]; positivity
  have ht : δ < G*D := by
    linarith only [hδ, hsmall, mul_le_mul_of_nonneg_right hcond hD]
  have hp : 0 < C := by linarith only [hC]
  have ha : 0 < α := by rw [hα]; positivity
  have hprofile := profile_large hn' hle
  have h0 : 0 < cost n (G^2/(μ*δ)) := lt_of_lt_of_le (by positivity) hprofile
  obtain ⟨hb, hv, hq⟩ := solve_spec hF hf hy hc hmin hμ hG hcond hE
  have hdist : ‖o-y‖ ≤ Real.sqrt (2*E/μ) := by
    rw [ho]
    exact distance hc hb hy hmin hμ hv
  constructor
  · apply R.good_query (by rwa [hd]) hC hα hG hδ ht hy hf hrows
    · have hD' : 0 < D := pos_of_mul_pos_right (hδ.trans ht) hG.le
      have hr : δ/(2*G) ≤ D := by
        apply (div_le_iff₀ (by positivity : 0 < 2*G)).mpr
        linarith only [hδ, ht]
      let b := (1-δ/(2*G)/D) • y
      have hyb : ‖y-b‖ ≤ δ/(2*G) := (inset_ball hy hD' (by positivity) hr).2.1
      have hh := norm_sub_le (o-y) (b-y)
      rw [sub_sub_sub_cancel_right, norm_sub_rev b y, norm_sub_rev o b] at hh
      exact hh.trans (add_le_add hdist hyb)
    · rw [hd, hN]
      refine le_trans ?_ (budget_gt _).le
      have hi : 600*C/α = 100*C/α * 6 := by ring
      rw [hi, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 100*C/α)
      linarith only [final_cost hn hμ hG hδ rfl hle he]
  · have hi : G^2/(μ*E) = n := by rw [he]; field_simp; ring
    have hu : argument D G μ E ≤ n := (min_le_right _ _).trans_eq hi
    have hq' := hq.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 76)) 2)
    rw [active_argument hμ hδ hsmall, hN]
    have hupper := budget_le (by positivity :
      0 ≤ 600*C/α * (1 + cost n (G^2/(μ*δ))))
    linarith only [hupper, hprofile, hq']

end Feasibility.Reductions.Restart
