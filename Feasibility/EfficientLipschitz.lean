import Feasibility.EfficientSearch

/-!
# Guarded Lipschitz minimization using the edit controller

The same factory drives every restart. A label is retained exactly when its
query lies in the original ball. Filtering these labels and choosing the
least stored response need no further oracle access. The access theorems
do not assume a correct oracle.
-/
noncomputable section
namespace Feasibility.Efficient
open Reductions Profile FreeLipschitz
open Free (V approximate exactOracle assess best best_spec cost_nonneg Access)
open scoped RealInnerProductSpace

variable {d : Type} [Fintype d] [DecidableEq d] (make : Factory d)
    {D r G δ B τ η μ : ℝ} {y o z : V d} {f : V d → ℝ} {F : V d → ℝ × V d}

theorem factor_pos : 0 < factor := by
  have hs := scale_pos
  have hp : 0 < Progress.α := by norm_num [Progress.α,Progress.w,Progress.c]
  unfold factor
  positivity

def records (F : V d → ℝ × V d) (D : ℝ) (o : V d) (B r : ℝ) : List (V d × ℝ) :=
  (search make (assess F D) o B r).filterMap (fun p => p.2.map (Prod.mk p.1))

def minimize (F : V d → ℝ × V d) (D : ℝ) (o : V d) (B r : ℝ) : V d × ℕ :=
  let L := records make F D o B r
  (best L,L.length)

theorem records_spec (F : V d → ℝ × V d) (D : ℝ) (o : V d) (B r : ℝ)
    (q : V d) (v : ℝ)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r) : (q,v) ∈ records make F D o B r →
    ‖q‖ ≤ D ∧ v = (F q).1 := by
  intro h
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp h
  rw [(search_spec (assess F D) o make B hn hr).2.1 a ha] at he
  by_cases hh : ‖a.1‖ ≤ D
  · simp only [assess,if_pos hh] at he
    change some (a.1,(F a.1).1) = some (q,v) at he
    rw [Option.some.injEq,Prod.mk.injEq] at he
    rw [← he.1, ← he.2]
    exact ⟨hh,rfl⟩
  · simp [assess,hh] at he

theorem records_count (F : V d → ℝ × V d) (D : ℝ) (o : V d) (B : ℝ)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r) :
    ((records make F D o B r).length : ℝ) ≤
      factor*(1+cost (Fintype.card d) (B^2/r^2)) := by
  refine le_trans ?_ ((search_spec (assess F D) o make B hn hr).1)
  exact Nat.cast_le.mpr (List.length_filterMap_le _ _)

/-- If no recorded objective value comes from an accurate point, every
search step is a unit cut with the required margin. -/
theorem accurate_record (hF : approximate f D τ η F)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r)
    (hball : ∀ u, ‖u-z‖ ≤ r → ‖u‖ ≤ D ∧ f u - f y ≤ δ)
    (hz : ‖z-o‖ ≤ B) :
    ∃ q v, (q,v) ∈ records make F D o B r ∧ f q - f y ≤ δ+τ := by
  by_contra! hbad
  apply (search_spec (assess F D) o make B hn hr).2.2 z hz
  intro a ha
  have hrow : Inexact.Row f D τ a.1 (assess F D a.1).1 := by
    by_cases h : ‖a.1‖ ≤ D
    · exact Or.inr ⟨h,_,(hF a.1 h).2,by simp [assess,h]⟩
    · exact Or.inl ⟨lt_of_not_ge h,by simp [assess,h]⟩
  have hb (h : ‖a.1‖ ≤ D) : δ+τ < f a.1 - f y := by
    apply hbad a.1 (F a.1).1
    apply List.mem_filterMap.mpr
    refine ⟨a,ha,?_⟩
    rw [(search_spec (assess F D) o make B hn hr).2.1 a ha]
    simp [assess,h]
  have hp (u : V d) (hu : ‖u-z‖ ≤ r) :=
    Inexact.preserves hrow hb (hball u hu).1 (hball u hu).2
  have hunit := (hp z (by rw [sub_self,norm_zero]; exact hr.le)).1
  exact ⟨hunit,ball_margin hr.le hunit (fun u hu => (hp u hu).2)⟩

theorem minimize_ball (hF : approximate f D τ η F)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r)
    (hball : ∀ u, ‖u-z‖ ≤ r → ‖u‖ ≤ D ∧ f u - f y ≤ δ)
    (hz : ‖z-o‖ ≤ B) :
    let p := minimize make F D o B r
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ+τ+2*η ∧
      (p.2 : ℝ) ≤ factor*(1+cost (Fintype.card d) (B^2/r^2)) := by
  obtain ⟨q,v,hm,hq⟩ := accurate_record make hF hn hr hball hz
  obtain ⟨b,hb,hle⟩ := best_spec hm
  obtain ⟨h₁,e₁⟩ := records_spec make _ _ _ _ _ _ _ hn hr hm
  obtain ⟨h₂,e₂⟩ := records_spec make _ _ _ _ _ _ _ hn hr hb
  rw [e₁,e₂] at hle
  exact ⟨h₂,Inexact.selection (hF _ h₂).1 (hF _ h₁).1 hle hq,records_count make F D o B hn hr⟩

def ordinary (F : V d → ℝ × V d) (D G δ : ℝ) : V d × ℕ :=
  if G*D ≤ δ then (0,0) else minimize make F D 0 D (δ/(2*G))

/-- The selected point is the best of the saved approximate values.
The output count excludes all the domain-only cuts. -/
theorem inexact (hF : approximate f D τ η F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 ≤ G) (hδ : 0 < δ) :
    let p := ordinary make F D G δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ+τ+2*η ∧
      (p.2 : ℝ) ≤ 4*factor*(1+cost (Fintype.card d) ((G*D/δ)^2)) := by
  have hD := (norm_nonneg _).trans hy
  have hp := factor_pos
  by_cases ht : G*D ≤ δ
  · have hτ : 0 ≤ τ := by
      have hh := (hF y hy).2 y hy
      rw [sub_self,inner_zero_right] at hh
      linarith only [hh]
    have hη := (abs_nonneg _).trans (hF y hy).1
    have hc := cost_nonneg hn (sq_nonneg (G*D/δ))
    rw [ordinary,if_pos ht]
    simp only [norm_zero,Nat.cast_zero]
    exact ⟨hD,by linarith only [zero_accurate hy hG hf ht,hτ,hη],by positivity⟩
  have ht' := lt_of_not_ge ht
  have hg := pos_of_mul_pos_left (hδ.trans ht') hD
  have hr : 0 < δ/(2*G) := by positivity
  obtain ⟨hz,hball⟩ := near_optimal_ball hy hg hδ ht' hf
  obtain ⟨hb,hv,hq⟩ := minimize_ball make (o:=0) (B:=D) hF hn hr hball (by rwa [sub_zero])
  rw [ordinary,if_neg ht]
  refine ⟨hb,hv,hq.trans ?_⟩
  rw [mul_comm 4, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith only [profile_four hn G hδ D]

theorem lipschitz (hF : exactOracle f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 ≤ G) (hδ : 0 < δ) :
    let p := ordinary make F D G δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧
      (p.2 : ℝ) ≤ 4*factor*(1+cost (Fintype.card d) ((G*D/δ)^2)) := by
  simpa only [add_zero,mul_zero] using inexact make hF.approx hf hy hn hG hδ

def solve (F : V d → ℝ × V d) (D G : ℝ) (o : V d) (B e : ℝ) : V d × ℕ :=
  if G*D ≤ e then (0,0)
  else minimize make F D o (B+e/(2*G)) (e/(2*G))

/-- Moving a boundary minimizer inward by at most r increases the
radius bound about the new origin from B to at most B+r. -/
theorem solve_spec (hF : exactOracle f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 < G)
    (o : V d) (B e : ℝ) (ho : ‖y-o‖ ≤ B) (he : 0 < e) :
    let p := solve make F D G o B e
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ e ∧
      (p.2 : ℝ) ≤ factor*(1+cost (Fintype.card d) (((B+e/(2*G))/(e/(2*G)))^2)) := by
  have hD := (norm_nonneg _).trans hy
  by_cases ht : G*D ≤ e
  · have hp := factor_pos
    have hc := cost_nonneg hn (sq_nonneg ((B+e/(2*G))/(e/(2*G))))
    rw [solve,if_pos ht]
    simp only [norm_zero,Nat.cast_zero]
    exact ⟨hD,zero_accurate hy hG.le hf ht,by positivity⟩
  have ht' := lt_of_not_ge ht
  have hDp := pos_of_mul_pos_right (he.trans ht') hG.le
  let r := e/(2*G)
  let z := (1-r/D) • y
  have hr : 0 < r := by unfold r; positivity
  have hrd : r ≤ D := by
    exact (div_le_iff₀ (by positivity : 0 < 2*G)).mpr (by linarith only [ht',he])
  have hz : ‖z-o‖ ≤ B+r := by
    have hh := norm_sub_le (y-o) (y-z)
    rw [sub_sub_sub_cancel_left] at hh
    exact hh.trans (add_le_add ho (inset_ball hy hDp hr.le hrd).2.1)
  have hh := minimize_ball make hF.approx hn hr (near_optimal_ball hy hG he ht' hf).2 hz
  rw [solve,if_neg ht,div_pow]
  simpa only [add_zero,mul_zero] using hh

/-- The actual number of domain-valid oracle calls across all restarts. -/
theorem strong_lipschitz (hF : exactOracle f D F) (hf : Regular f G D) (hy : ‖y‖ ≤ D)
    (hc : ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ / 2 * ‖u‖^2))
    (hmin : ∀ u, ‖u‖ ≤ D → f y ≤ f u)
    (hμ : 0 < μ) (hG : 0 < G) (hcond : μ*D ≤ G/2) (hδ : 0 < δ)
    (hn : 0 < Fintype.card d) :
    let n := (Fintype.card d : ℝ)
    let p := FreeLipschitz.runCount (solve make F D G) n D G μ δ
    ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧
      (p.2 : ℝ) ≤ 200*factor*(1+cost n (min ((G*D/δ)^2) (G^2/(μ*δ)))) := by
  have hp : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast hn
  exact FreeLipschitz.strongCount (solve_spec make hF hf hy (lt_of_lt_of_le one_pos hp) hG)
    hy hc hmin hμ hG hcond hδ hp factor_pos.le

theorem minimize_access (D : ℝ) (o : V d) (B r : ℝ) :
    Access (fun q => ‖q‖ ≤ D) (fun F => minimize make F D o B r) := by
  have hs (q : V d) : Access (fun u => ‖u‖ ≤ D) (fun F : V d → ℝ × V d =>
      (assess F D q, if (assess F D q).2.isSome then 1 else 0)) := by
    by_cases h : ‖q‖ ≤ D
    · simp only [assess,if_pos h,Option.isSome_some,if_true]
      exact Access.one (allowed := fun u : V d => ‖u‖ ≤ D) q h (fun a : ℝ × V d => (Reductions.inward a.2,some a.1))
    · simp only [assess,if_neg h,Option.isSome_none,Bool.false_eq_true,if_false]
      exact Access.done _
  have hh := search_access o make (act := fun F => assess F D) (paid := Option.isSome) hs B r
  have hb := hh.map (fun L => best (L.filterMap (fun p => p.2.map (Prod.mk p.1))))
  have he (a : V d × Option ℝ) : (a.2.map (Prod.mk a.1)).isSome = a.2.isSome := by
    cases a.2 <;> rfl
  simp only [minimize, records, List.length_filterMap_eq_countP, he]
  exact hb

theorem ordinary_access (D G δ : ℝ) :
    Access (fun q : V d => ‖q‖ ≤ D) (fun F => ordinary make F D G δ) := by
  unfold ordinary
  split
  · exact Access.done _
  · exact minimize_access make _ _ _ _

theorem solve_access (D G : ℝ) (o : V d) (B e : ℝ) :
    Access (fun q => ‖q‖ ≤ D) (fun F => solve make F D G o B e) := by
  unfold solve
  split
  · exact Access.done _
  · exact minimize_access make _ _ _ _

theorem phases_access (D G μ : ℝ) (k : ℕ) (e : ℝ) :
    Access (fun q : V d => ‖q‖ ≤ D) (fun F => phases (solve make F D G) μ k e) := by
  induction k generalizing e with
  | zero => simp only [phases]; exact solve_access make _ _ _ _ _
  | succ k ih =>
    simp only [phases]
    exact (ih (2*e)).bind (f := fun o F => solve make F D G o (Real.sqrt (4*e/μ)) e)
      (fun o => solve_access make _ _ _ _ _)

theorem warm_access (D G μ E : ℝ) :
    Access (fun q : V d => ‖q‖ ≤ D) (fun F => warm (solve make F D G) D μ E) := by
  unfold warm
  split
  · exact phases_access make _ _ _ _ _
  · exact Access.done _

theorem strong_access (D G μ δ : ℝ) :
    Access (fun q : V d => ‖q‖ ≤ D) (fun F =>
      runCount (solve make F D G) (Fintype.card d) D G μ δ) := by
  unfold runCount
  split
  · exact solve_access make _ _ _ _ _
  split
  · exact warm_access make _ _ _ _
  let E := G^2/(μ*(Fintype.card d : ℝ))
  exact (warm_access make D G μ E).bind
    (f := fun o F => solve make F D G o (Real.sqrt (2*E/μ)) δ)
    (fun o => solve_access make _ _ _ _ _)

end Feasibility.Efficient
