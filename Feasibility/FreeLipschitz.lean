import Feasibility.ReductionsStrong

/-!
Restart a plain Lipschitz solver for the strongly convex problem. All
centers, radii, and call budgets are computed without access to the
minimizer. The second component sums the actual query counts. Each stage
budget includes an additive constant.
-/
noncomputable section
namespace Feasibility.FreeLipschitz
open Profile Reductions.Restart
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {solve : X → ℝ → ℝ → X × ℕ} {f : X → ℝ} {y : X} {C n D G μ δ E : ℝ}

/-- The coarse stage starts at the origin and uses accuracy 2^k times the
requested target. Each remaining stage halves the previous accuracy. -/
def phases (solve : X → ℝ → ℝ → X × ℕ) (μ : ℝ) : ℕ → ℝ → X × ℕ
  | 0, e => solve 0 (Real.sqrt (4*e/μ)) e
  | k+1, e =>
    let p := phases solve μ k (2*e)
    let s := solve p.1 (Real.sqrt (4*e/μ)) e
    (s.1, p.2 + s.2)

def warm (solve : X → ℝ → ℝ → X × ℕ) (D μ E : ℝ) : X × ℕ :=
  if h : 0 < E ∧ E ≤ μ*D^2 then
    phases solve μ (Nat.find (phases_count h.1 h.2)) E
  else (0,0)

def runCount (solve : X → ℝ → ℝ → X × ℕ) (n D G μ δ : ℝ) : X × ℕ :=
  if μ*D^2 ≤ δ then solve 0 D δ
  else if G^2/(μ*δ) ≤ n then warm solve D μ δ
  else
    let E := G^2/(μ*n)
    let p := warm solve D μ E
    let s := solve p.1 (Real.sqrt (2*E/μ)) δ
    (s.1, p.2 + s.2)

private theorem plain_cost (hn : 0 < n) (hG : 0 < G) (hδ : 0 < δ) (D : ℝ) :
    cost n (((D+δ/(2*G))/(δ/(2*G)))^2) ≤ 2 + 8 * cost n ((G*D/δ)^2) := by
  let r := δ/(2*G)
  let v := (G*D/δ)^2 / n
  have hr : 0 < r := by unfold r; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have he : ((D+r)/r)^2/n ≤ 2/n + 8*v := by
    have hh : (D+r)^2 ≤ 2*r^2 + 2*D^2 := by linarith only [sq_nonneg (D-r)]
    rw [div_pow]
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh (sq_nonneg r)) hn.le).trans_eq ?_
    unfold r v
    field_simp
    ring
  have h8 : 1 + 8*v ≤ (1+v)^8 := by
    simpa using one_add_mul_le_pow (by linarith : -2 ≤ v) 8
  have ht : 1 + ((D+r)/r)^2/n ≤ (1+2/n)*(1+v)^8 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 1+2/n))
    linarith only [he, show 0 ≤ 2/n*v by positivity]
  have hl := Real.log_le_log (by positivity : 0 < 1+((D+r)/r)^2/n) ht
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  norm_num at hl
  change n * Real.log (1+((D+r)/r)^2/n) ≤ 2 + 8*(n*Real.log (1+v))
  have hs : n * Real.log (1+2/n) ≤ 2 := (sandwich hn (by norm_num : (0:ℝ) ≤ 2)).2
  linarith only [mul_le_mul_of_nonneg_left hl hn.le,hs]

private theorem phase_cost (hn : 0 < n) (hG : 0 < G) (hδ : 0 < δ)
    (hμ : 0 < μ) (hlevel : μ*δ ≤ G^2) (hC : 0 ≤ C) :
    C * (1+cost n (((Real.sqrt (4*δ/μ)+δ/(2*G))/(δ/(2*G)))^2))
      ≤ 35 * C * (G^2/(μ*δ)) := by
  have hh := plain_cost hn hG hδ (Real.sqrt (4*δ/μ))
  have he := (sandwich hn (sq_nonneg (G*Real.sqrt (4*δ/μ)/δ))).2
  have hi : (G*Real.sqrt (4*δ/μ)/δ)^2 = 4 * (G^2/(μ*δ)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have h1 := (one_le_div (by positivity : 0 < μ*δ)).mpr hlevel
  rw [show 35*C*(G^2/(μ*δ)) = C*(35*(G^2/(μ*δ))) by ring]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [hh,he,hi,h1]

private theorem stages
    (hs : ∀ (o : X) (B e : ℝ), ‖y-o‖ ≤ B → 0 < e →
      ‖(solve o B e).1‖ ≤ D ∧ f (solve o B e).1 - f y ≤ e ∧
      ((solve o B e).2 : ℝ) ≤ C*(1+cost n (((B+e/(2*G))/(e/(2*G)))^2)))
    (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u) (hμ : 0 < μ) (hG : 0 < G)
    (hcond : μ*D ≤ G/2) (hn : 0 < n) (hC : 0 ≤ C)
    (k : ℕ) (hδ : 0 < δ) (hlo : 2^k * δ ≤ μ*D^2) (hhi : μ*D^2 < 2^(k+1)*δ) :
    let p := phases solve μ k δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧ (p.2 : ℝ) ≤ 70 * C * (G^2/(μ*δ)) := by
  induction k generalizing δ with
  | zero =>
    rw [pow_zero, one_mul] at hlo
    have hstart : ‖y-(0:X)‖ ≤ Real.sqrt (4*δ/μ) := by
      rw [sub_zero]
      apply hy.trans
      apply Real.le_sqrt_of_sq_le
      apply (le_div_iff₀ hμ).mpr
      norm_num at hhi
      linarith
    have hh := pow_le_pow_left₀ (mul_nonneg hμ.le ((norm_nonneg _).trans hy))
      (show μ*D ≤ G by linarith) 2
    have hl : μ*δ ≤ G^2 := by linarith only [hh,mul_le_mul_of_nonneg_left hlo hμ.le]
    obtain ⟨hb, hv,hbq⟩ := hs 0 _ δ hstart hδ
    exact ⟨hb, hv, (hbq.trans (phase_cost hn hG hδ hμ hl hC)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  | succ k ih =>
    let p := phases solve μ k (2*δ)
    have h₁ : 2^k*(2*δ) ≤ μ*D^2 := by rwa [← mul_assoc, ← pow_succ]
    have h₂ : μ*D^2 < 2^(k+1)*(2*δ) := by rwa [← mul_assoc, ← pow_succ]
    obtain ⟨hp,hv,hq⟩ := ih (by positivity) h₁ h₂
    have hstart : ‖y-p.1‖ ≤ Real.sqrt (4*δ/μ) := by
      rw [norm_sub_rev]
      have ht := distance hc (x:=p.1) hp (y:=y) hy hmin hμ hv
      rwa [← mul_assoc, show (2:ℝ)*2 = 4 by norm_num] at ht
    have hsmall : δ ≤ μ*D^2 := (le_mul_of_one_le_left hδ.le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hlo
    have hh := pow_le_pow_left₀ (mul_nonneg hμ.le ((norm_nonneg _).trans hy))
      (show μ*D ≤ G by linarith) 2
    have hl : μ*δ ≤ G^2 := by linarith only [hh,mul_le_mul_of_nonneg_left hsmall hμ.le]
    obtain ⟨hb,hv',hbq⟩ := hs p.1 _ δ hstart hδ
    refine ⟨hb,hv', ?_⟩
    change ((p.2 + (solve p.1 (Real.sqrt (4*δ/μ)) δ).2 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    refine (add_le_add hq (hbq.trans (phase_cost hn hG hδ hμ hl hC))).trans_eq ?_
    ring

/-- For very high precision, prepare a point at the critical radius. If the
critical accuracy exceeds the initial scale no reduction is needed. -/
private theorem warm_spec
    (hs : ∀ (o : X) (B e : ℝ), ‖y-o‖ ≤ B → 0 < e →
      ‖(solve o B e).1‖ ≤ D ∧ f (solve o B e).1 - f y ≤ e ∧
      ((solve o B e).2 : ℝ) ≤ C*(1+cost n (((B+e/(2*G))/(e/(2*G)))^2)))
    (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u) (hμ : 0 < μ) (hG : 0 < G)
    (hcond : μ*D ≤ G/2) (hn : 0 < n) (hC : 0 ≤ C) (hE : 0 < E) :
    let p := warm solve D μ E
    ‖y-p.1‖ ≤ Real.sqrt (2*E/μ) ∧ (p.2 : ℝ) ≤ 70 * C * (G^2/(μ*E)) := by
  by_cases h : 0 < E ∧ E ≤ μ*D^2
  · rw [warm,dif_pos h]
    obtain ⟨hl,hu⟩ := Nat.find_spec (phases_count h.1 h.2)
    obtain ⟨hb,hv,hq⟩ := stages hs hy hc hmin hμ hG hcond hn hC _ hE hl hu
    exact ⟨(norm_sub_rev _ _).le.trans (distance hc hb hy hmin hμ hv),hq⟩
  · rw [warm,dif_neg h]
    have hu : μ*D^2 < E := lt_of_not_ge (fun he => h ⟨hE,he⟩)
    simp only [sub_zero, Nat.cast_zero]
    refine ⟨hy.trans (Real.le_sqrt_of_sq_le ?_), by positivity⟩
    exact (le_div_iff₀ hμ).mpr (by linarith)

/-- A single call, a sequence of halving stages, or the same sequence
followed by one final high-precision call. The branch and all targets use
only public parameters. No regularity of the stage centers is required. -/
theorem strongCount
    (hs : ∀ (o : X) (B e : ℝ), ‖y-o‖ ≤ B → 0 < e →
      ‖(solve o B e).1‖ ≤ D ∧ f (solve o B e).1 - f y ≤ e ∧
      ((solve o B e).2 : ℝ) ≤ C*(1+cost n (((B+e/(2*G))/(e/(2*G)))^2)))
    (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u)
    (hμ : 0 < μ) (hG : 0 < G) (hcond : μ*D ≤ G/2) (hδ : 0 < δ)
    (hn : 1 ≤ n) (hC : 0 ≤ C) :
    let p := runCount solve n D G μ δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧
    (p.2 : ℝ) ≤ 200 * C * (1 + cost n (min ((G*D/δ)^2) (G^2/(μ*δ)))) := by
  have hn' : 0 < n := by linarith only [hn]
  have hnn (v : ℝ) (hv : 0 ≤ v) : 0 ≤ cost n v :=
    (show 0 ≤ n*v/(n+v) by positivity).trans (sandwich hn' hv).1
  change _ ∧ _ ∧ _ ≤ 200 * C * (1 + cost n (argument D G μ δ))
  by_cases h : μ*D^2 ≤ δ
  · rw [runCount, if_pos h, inactive_argument hμ hδ h]
    obtain ⟨hb,hv,hbq⟩ := hs 0 D δ (by simpa using hy) hδ
    refine ⟨hb,hv,?_⟩
    apply hbq.trans
    rw [mul_comm 200, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [plain_cost hn' hG hδ D, hnn _ (sq_nonneg (G*D/δ))]
  have hl := le_of_not_ge h
  rw [runCount, if_neg h, active_argument hμ hδ hl]
  by_cases ht : G^2/(μ*δ) ≤ n
  · have hh := And.intro hδ hl
    rw [if_pos ht, warm, dif_pos hh]
    obtain ⟨h₁,h₂⟩ := Nat.find_spec (phases_count hh.1 hh.2)
    obtain ⟨hb,hv,hq⟩ := stages hs hy hc hmin hμ hG hcond hn' hC _ hδ h₁ h₂
    refine ⟨hb,hv,hq.trans ?_⟩
    rw [mul_comm 70, mul_assoc, mul_comm 200, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [(small hn' (by positivity) ht).1, hnn (G^2/(μ*δ)) (by positivity)]
  · rw [if_neg ht]
    let E := G^2/(μ*n)
    let p := warm solve D μ E
    have hE : 0 < E := by unfold E; positivity
    obtain ⟨hd,hq⟩ := warm_spec hs hy hc hmin hμ hG hcond hn' hC hE
    obtain ⟨hb,hv,hbq⟩ := hs p.1 _ δ hd hδ
    refine ⟨hb,hv,?_⟩
    have hi : G^2/(μ*E) = n := by unfold E; field_simp; ring
    rw [hi] at hq
    have hvn := le_of_not_ge ht
    have hf := final_cost hn hμ hG hδ rfl hvn (show E = G^2/(μ*n) from rfl)
    change ((p.2 + (solve p.1 (Real.sqrt (2*E/μ)) δ).2 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add]
    refine (add_le_add hq hbq).trans ?_
    rw [div_pow]
    rw [mul_comm 70, mul_assoc, ← mul_add, mul_comm 200, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [hf, profile_large hn' hvn, hn]

end Feasibility.FreeLipschitz
