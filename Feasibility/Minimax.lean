import Feasibility.QueryTheorem
import Feasibility.FreeSmoothSolves
import Feasibility.FreeOraclesSolves

/-! # The minimax query value

For a fixed arbitrary tape law, take the infimum of all admissible
nonnegative uniform expected budgets. The internal state type can itself
vary with the algorithm. We instantiate both directions with identical
solver predicates, including the output and stopping semantics.
The corresponding algorithms on the larger domains, independent of the
world indexing in the admissible families, are in QueryTheorem.
-/
noncomputable section
namespace Feasibility.Minimax
open Disclosure.Simulation MeasureTheory Profile Free
variable {n : ℕ} {D r G L δ μ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  (ν : Measure Ω) [IsProbabilityMeasure ν]

def sep (n : ℕ) (D r : ℝ) : Set ℝ :=
  {Q | 0 ≤ Q ∧ ∃ p : Ω → Separation.Program (Query.Space n), Separation.Solves ν p D r Q}

def lip (n : ℕ) (μ G D δ : ℝ) : Set ℝ :=
  {Q | 0 ≤ Q ∧ ∃ (H : Type) (P : Ω → Policy (Query.Space n) (ℝ × Query.Space n) H)
    (h : Ω → H), LipschitzLower.Solves ν P h μ G D δ Q}

def grad (n : ℕ) (μ L D δ : ℝ) : Set ℝ :=
  {Q | 0 ≤ Q ∧ ∃ (H : Type) (P : Ω → Policy (Query.Space n) (ℝ × Query.Space n) H)
    (h : Ω → H), SolvesSmooth ν P h Q μ L D δ}

/-- An explicit nonempty budget set and the sharp profile up to constants. -/
def matchesRate (S : Set ℝ) (b v : ℝ) :=
  S.Nonempty ∧ (1+cost b v)/1000000000000 ≤ 1+sInf S ∧
  1+sInf S ≤ Query.upper*(1+cost b v)

private theorem compare_budget {S : Set ℝ} {b v a : ℝ}
    (hb : 0 < b) (hv : 0 ≤ v) (ha : a ≤ 200*factor)
    (hs : a*(1+cost b v) ∈ S)
    (hl : ∀ Q ∈ S, 1+cost b v ≤ 1000000000000*(1+Q)) :
    matchesRate S b v := by
  have hn : S.Nonempty := ⟨_,hs⟩
  have lb : ∀ Q ∈ S, (1+cost b v)/1000000000000-1 ≤ Q := by
    intro Q hQ
    linarith only [hl Q hQ]
  have h1 := le_csInf hn lb
  have h2 := csInf_le (show BddBelow S from ⟨_,lb⟩) hs
  have h3 := cost_nonneg hb hv
  have h4 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1+cost b v by positivity)
  have h5 : 1 ≤ factor := by norm_num [factor,C,gain]
  have h6 := mul_nonneg factor_pos.le h3
  unfold matchesRate Query.upper
  exact ⟨hn,by linarith only [h1],by linarith only [h2,h4,h5,h6]⟩

theorem separation (hn : 0 < n) (hD : 0 ≤ D) (hr : 0 < r) :
    matchesRate (sep ν n D r) n (D^2/r^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have := cost_nonneg hp (show 0 ≤ D^2/r^2 by positivity)
  have hf := factor_pos
  refine compare_budget hp (by positivity) (a:=factor) (by linarith)
    ⟨by positivity,?_⟩ ?_
  · obtain ⟨p,hp'⟩ := separation_solves ν hn D hr
    exact ⟨_,hp'⟩
  · rintro Q ⟨hQ,p,hp'⟩
    linarith only [Theorem24.separation hn hD hr hQ hp',hQ]

theorem lipschitz (hn : 0 < n) (hD : 0 ≤ D) (hG : 0 ≤ G) (hδ : 0 < δ) :
    matchesRate (lip ν n 0 G D δ) n ((G*D/δ)^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have := cost_nonneg hp (sq_nonneg (G*D/δ))
  have hf := factor_pos
  refine compare_budget hp (sq_nonneg _) (a:=4*factor) (by linarith)
    ⟨by positivity,?_⟩ ?_
  · obtain ⟨p,hp'⟩ := lipschitz_solves ν hn D hG hδ
    exact ⟨_,_,_,hp'⟩
  · rintro Q ⟨hQ,H,P,h,hs⟩
    linarith only [Theorem24.lipschitz hn hD hG hδ hQ hs,hQ]

theorem lipschitz_strong (hn : 0 < n) (hμ : 0 < μ) (hD : 0 < D)
    (hd : μ*D ≤ G/2) (hδ : 0 < δ) :
    matchesRate (lip ν n μ G D δ) n (min ((G*D/δ)^2) (G^2/(μ*δ))) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv : 0 ≤ min ((G*D/δ)^2) (G^2/(μ*δ)) := le_min (sq_nonneg _) (by positivity)
  have := cost_nonneg hp hv
  have hf := factor_pos
  refine compare_budget hp hv (a:=200*factor) le_rfl ⟨by positivity,?_⟩ ?_
  · obtain ⟨p,hp'⟩ := strong_lipschitz_solves ν hn hμ
      (show 0 < G by linarith [mul_pos hμ hD]) hd hδ
    exact ⟨_,_,_,hp'⟩
  · rintro Q ⟨hQ,H,P,h,hs⟩
    linarith only [Theorem24.lipschitz_strong hn hμ hD hd hδ hQ hs,hQ]

theorem smooth (hn : 0 < n) (hD : 0 ≤ D) (hL : 0 ≤ L) (hδ : 0 < δ) :
    matchesRate (grad ν n 0 L D δ) n (D*Real.sqrt (L/δ)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have := cost_nonneg hp (show 0 ≤ D*Real.sqrt (L/δ) by positivity)
  have hf := factor_pos
  refine compare_budget hp (by positivity) (a:=factor+1) (by norm_num [factor,C,gain])
    ⟨by positivity,?_⟩ ?_
  · obtain ⟨p,hp'⟩ := Lift.smooth_solves ν hn D hL hδ
    exact ⟨_,_,_,hp'⟩
  · rintro Q ⟨hQ,H,P,h,hs⟩
    linarith only [Theorem24.smooth hn hD hL hδ hQ hs,hQ]

theorem smooth_strong (hn : 0 < n) (hD : 0 ≤ D) (hμ : 0 < μ) (hr : 2 ≤ L/μ)
    (hδ : 0 < δ) :
    matchesRate (grad ν n μ L D δ) (min (n:ℝ) (Real.sqrt (L/μ))) (D*Real.sqrt (L/δ)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < L := by linarith [(le_div_iff₀ hμ).mp hr]
  have hb : 0 < min (n:ℝ) (Real.sqrt (L/μ)) := lt_min hp (by positivity)
  have := cost_nonneg hb (show 0 ≤ D*Real.sqrt (L/δ) by positivity)
  have hf := factor_pos
  refine compare_budget hb (by positivity) (a:=factor+1) (by norm_num [factor,C,gain])
    ⟨by positivity,?_⟩ ?_
  · obtain ⟨p,hp'⟩ := Lift.strong_smooth_solves ν hn D hμ (L:=L) (by linarith) hδ
    exact ⟨_,_,_,hp'⟩
  · rintro Q ⟨hQ,H,P,h,hs⟩
    exact Theorem24.smooth_strong hn hD hμ hr hδ hQ hs

end Feasibility.Minimax
