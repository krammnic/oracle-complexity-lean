import Feasibility.GridEnergy

/-!
# Minimizing the penalty in each occupied cell

Only the coordinates in V are gridded. A large coefficient on the residual
forces all these minima away from faces that do not meet the fiber. This
uses compactness of a sublevel of the power sum, even for unbounded fibers.
-/
noncomputable section
namespace Feasibility.Grid
open Set Filter Topology
variable {I J : Type} {L D k : ℕ}

def lo (ρ : ℝ) (j : Fin L) := -2 + (j.val:ℝ)*ρ
def hi (ρ : ℝ) (j : Fin L) := lo ρ j + ρ
def cell (V : Set I) (ρ : ℝ) (c : I → Fin L) : Set (I → ℝ) :=
  {x | ∀ i ∈ V, x i ∈ Icc (lo ρ (c i)) (hi ρ (c i))}

def fixed (a : I → Option Bool) := {i | a i ≠ none}
def target (ρ : ℝ) (c : I → Fin L) (a : I → Option Bool) (i : I) :=
  if a i = some true then hi ρ (c i) else lo ρ (c i)

def face (ρ : ℝ) (c : I → Fin L) (a : I → Option Bool) : Set (I → ℝ) :=
  {x | ∀ i ∈ fixed a, x i = target ρ c a i}

open Classical in
def tag (V : Set I) (ρ : ℝ) (c : I → Fin L) (x : I → ℝ) (i : I) : Option Bool :=
  if i ∈ V then
    if x i = hi ρ (c i) then some true
    else if x i = lo ρ (c i) then some false else none
  else none

variable {V : Set I} {ρ : ℝ} {c : I → Fin L} {x : I → ℝ}

theorem tag_face (V : Set I) (ρ : ℝ) (c : I → Fin L) (x : I → ℝ) :
    x ∈ face ρ c (tag V ρ c x) := by
  classical
  intro i hi'
  change tag V ρ c x i ≠ none at hi'
  simp only [target,tag] at *
  split_ifs at * <;> simp_all

theorem tag_interior (hx : x ∈ cell V ρ c) (i : I) (hi' : i ∈ V)
    (hn : tag V ρ c x i = none) : x i ∈ Ioo (lo ρ (c i)) (hi ρ (c i)) := by
  classical
  simp only [tag, if_pos hi'] at hn
  obtain ⟨ha,hb⟩ := hx i hi'
  split_ifs at hn
  rename_i h₁ h₂
  exact ⟨lt_of_le_of_ne ha (Ne.symm h₂),lt_of_le_of_ne hb h₁⟩

theorem closed_cell [Fintype I] (V : Set I) (ρ : ℝ) (c : I → Fin L) :
    IsClosed (cell V ρ c) := by
  simp only [cell,setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_Icc.preimage (continuous_apply i)

theorem closed_face [Fintype I] (ρ : ℝ) (c : I → Fin L) (a : I → Option Bool) :
    IsClosed (face ρ c a) := by
  simp only [face,setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

theorem vary_cell [DecidableEq I] (hx : x ∈ cell V ρ c) (i : I)
    (hn : tag V ρ c x i = none) :
    ∀ᶠ s : ℝ in 𝓝 0, vary x i s ∈ cell V ρ c := by
  have hh : ∀ᶠ s : ℝ in 𝓝 0, i ∈ V → vary x i s i ∈ Icc (lo ρ (c i)) (hi ρ (c i)) := by
    by_cases hm : i ∈ V
    · have h := tag_interior hx i hm hn
      have hc : ContinuousAt (fun s => vary x i s i) 0 := (vary_deriv x i i).continuousAt
      filter_upwards [hc (Icc_mem_nhds (by simpa using h.1) (by simpa using h.2) :
        Icc (lo ρ (c i)) (hi ρ (c i)) ∈ 𝓝 (vary x i 0 i))] with s hs _
      exact hs
    · exact Eventually.of_forall fun _ hi' => (hm hi').elim
  filter_upwards [hh] with s hs j hj
  by_cases he : j = i
  · subst j; exact hs hj
  · simpa only [vary,if_neg he,add_zero] using hx j hj

variable [Fintype I] [Fintype J] {F : (I → ℝ) → J → ℝ} {y : J → ℝ}

theorem separate (hF : ∀ j, Poly D (fun x => F x j)) (B : ℝ)
    {S : Set (I → ℝ)} (hS : IsClosed S) (ha : ∀ x ∈ S, F x ≠ y) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ S, cost D x ≤ B → B < t * loss F y x := by
  let T := {x | cost D x ≤ B} ∩ S
  by_cases ne : T.Nonempty
  · obtain ⟨z,hz,hmin⟩ := ((sublevel D B).inter_right hS).exists_isMinOn ne
      (loss_poly hF y).smooth.continuous.continuousOn
    have hp := loss_pos (ha z hz.2)
    filter_upwards [eventually_gt_atTop (B / loss F y z),eventually_ge_atTop 0] with t ht ht' x hx hB
    exact ((div_lt_iff₀ hp).mp ht).trans_le (mul_le_mul_of_nonneg_left (hmin ⟨hB,hx⟩) ht')
  · exact Eventually.of_forall fun _ x hx hB => (ne ⟨x,hB,hx⟩).elim

open Classical in
def Sparse (F : (I → ℝ) → J → ℝ) (ρ : ℝ) (L k : ℕ) (y : J → ℝ) :=
  ∀ (c : I → Fin L) (a : I → Option Bool), k < Fintype.card (fixed a) →
    ∀ x ∈ face ρ c a, F x ≠ y

variable [DecidableEq I]

open Classical in
/-- Simultaneous stationarity in all the free coordinate directions. -/
theorem minimize (hF : ∀ j, Poly D (fun x => F x j)) (hs : Sparse F ρ L k y)
    (hc : ∃ x ∈ cell V ρ c, F x = y) :
    ∀ᶠ t : ℝ in atTop, ∃ x ∈ cell V ρ c,
      Fintype.card (fixed (tag V ρ c x)) ≤ k ∧
      ∀ i, tag V ρ c x i = none →
        IsLocalMin (fun s => cost D (vary x i s) + t * loss F y (vary x i s)) 0 := by
  obtain ⟨z,hz,he⟩ := hc
  let B := cost D z
  have hh : ∀ᶠ t : ℝ in atTop, ∀ a : I → Option Bool, k < Fintype.card (fixed a) →
      ∀ x ∈ face ρ c a, cost D x ≤ B → B < t * loss F y x := by
    apply eventually_all.mpr
    intro a
    by_cases h : k < Fintype.card (fixed a)
    · exact (separate hF B (closed_face ρ c a) (hs c a h)).mono (fun _ hp _ => hp)
    · exact Eventually.of_forall fun _ ha => (h ha).elim
  filter_upwards [hh,eventually_ge_atTop 0] with t ht ht'
  let g (x : I → ℝ) := cost D x + t * loss F y x
  have hg : Continuous g :=
    (cost_cont D).add (continuous_const.mul (loss_poly hF y).smooth.continuous)
  obtain ⟨x,hx,hmin⟩ := ((sublevel D B).inter_right (closed_cell V ρ c)).exists_isMinOn
    ⟨z,show cost D z ≤ B from le_rfl,hz⟩ hg.continuousOn
  have hz' : g z = B := by simp [g,loss_zero he,B]
  have hb : g x ≤ B := (hmin ⟨show cost D z ≤ B from le_rfl,hz⟩).trans_eq hz'
  refine ⟨x,hx.2,?_,?_⟩
  · by_contra! h
    have := ht _ h x (tag_face V ρ c x) hx.1
    unfold g at hb
    linarith [cost_nonneg D x]
  · intro i hi'
    filter_upwards [vary_cell hx.2 i hi'] with s hs'
    rw [vary_zero]
    change g x ≤ g (vary x i s)
    by_cases h : cost D (vary x i s) ≤ B
    · exact hmin ⟨h,hs'⟩
    · exact hb.trans ((le_of_not_ge h).trans
        (le_add_of_nonneg_right (mul_nonneg ht' (Finset.sum_nonneg fun _ _ => sq_nonneg _))))

end Feasibility.Grid
