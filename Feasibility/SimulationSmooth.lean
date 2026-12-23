import Feasibility.SimulationLevels
import Feasibility.Padding

/-!
# Exact adaptive oracle simulation for the smooth nested cubes

Instantiate all pre-sampled worlds using the concrete finite sign-offset
family. The pairwise screening proof compares the two optimization
problems on their common visible face. This is needed even though the
chosen full-simplex maximizers are defined separately for each input.
-/
noncomputable section
namespace Feasibility.Disclosure.Simulation

open Feasibility.Screening Feasibility.Screening.Cubes
open scoped Classical
variable {m S : ℕ}

theorem common_answer (D E : Data m) (x : V m) (s : Fin S) (k : Fin m)
    (hd : 3*D.r s/16 ≤ D.linear x s k 0) (he : 3*E.r s/16 ≤ E.linear x s k 0)
    (same : ∀ j : Index m S,
      (D.visible x s k j ↔ E.visible x s k j) ∧
      (D.visible x s k j → D.raw S x j = E.raw S x j ∧
        D.W S j = E.W S j ∧ D.rawSlope S x j = E.rawSlope S x j)) :
    D.objective S x = E.objective S x ∧ D.grad S x = E.grad S x := by
  have hoff (j) (hj : ¬ D.visible x s k j) : E.opt S x j = 0 :=
    E.hidden_zero x s k he j (mt (same j).1.mpr hj)
  have heq (p : Index m S → ℝ) (hp : ∀ j, ¬ D.visible x s k j → p j = 0) :
      score (D.raw S x) (D.W S) p = score (E.raw S x) (E.W S) p := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : D.visible x s k j
    · obtain ⟨hr,hw,_⟩ := (same j).2 hj
      rw [hr,hw]
    · simp [hp j hj]
  have hgr : gradient (D.rawSlope S x) (E.opt S x) =
      gradient (E.rawSlope S x) (E.opt S x) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : D.visible x s k j
    · rw [((same j).2 hj).2.2]
    · simp [hoff j hj]
  have ho := E.raw_opt S x
  have hmax (p : Index m S → ℝ) (hp : OnSimplex p)
      (hp' : ∀ j, ¬ D.visible x s k j → p j = 0) :
      score (D.raw S x) (D.W S) p ≤ score (D.raw S x) (D.W S) (E.opt S x) := by
    rw [heq p hp',heq _ hoff]
    exact ho.2 p hp
  obtain ⟨hv,hg⟩ := D.oracle_recovery x s k hd _ ho.1 hoff hmax
  rw [hv,heq _ hoff,E.shift S x ho.1,hg,hgr,← E.gradient_original]
  exact ⟨rfl,rfl⟩

/-- Smooth-family parameters. The selected levels must all force a strict
gap for an output interrupted by a stopping score. -/
structure Parameters (m S : ℕ) where
  μ : ℝ
  L : ℝ
  R : ℝ
  δ : ℝ
  hm : 0 < m
  hμ : 0 ≤ μ
  hL : μ < L
  hR : 0 < R
  hk : 409600 * μ * (m : ℝ)^2 ≤ L-μ
  levels : ∀ s : Fin S,
    let r := R / Real.sqrt m / 64^s.val
    δ < ((L-μ)/(4096*m)*r)*r/8

namespace Parameters
variable (p : Parameters m S)

def u (θ : World m S) (t : ℕ) (j : Fin m) : ℝ :=
  if h : t < S then if (θ (j,⟨t,h⟩)).1 then 1 else -1 else 1

def b (θ : World m S) (t : ℕ) (j : Fin m) : ℝ :=
  if h : t < S then 3/16 + ((θ (j,⟨t,h⟩)).2.val : ℝ) / (1024*m) else 3/16

theorem signs (θ : World m S) (t : ℕ) (j : Fin m) : u θ t j = 1 ∨ u θ t j = -1 := by
  unfold u
  split
  · split <;> simp
  · exact Or.inl rfl

theorem offsets (hm : 0 < m) (θ : World m S) (t : ℕ) (j : Fin m) :
    b θ t j ∈ Set.Icc (3/16) (1/4) := by
  unfold b
  split
  · rename_i h
    have hl : ((θ (j,⟨t,h⟩)).2.val : ℝ) < 64*m := by
      exact_mod_cast (θ (j,⟨t,h⟩)).2.isLt
    refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith
  · exact ⟨le_rfl,by norm_num⟩

def data (θ : World m S) : Data m :=
  Data.build p.hm p.μ p.L p.R p.hμ p.hL p.hR p.hk (u θ) (b θ)
    (signs θ) (offsets p.hm θ)

def oracle : Oracle m S (V m) (ℝ × V m) where
  reply θ x := ((p.data θ).objective S x, (p.data θ).grad S x)
  good θ x := (p.data θ).objective S x - (p.data θ).objective S ((p.data θ).c S) ≤ p.δ

def paddedOracle (q : ℕ) : Oracle m S (Data.Full m q) (ℝ × Data.Full m q) where
  reply θ x := ((p.data θ).padded S q x, (p.data θ).paddedGrad S q x)
  good θ x := (p.data θ).padded S q x -
    (p.data θ).padded S q (Data.liftPoint q ((p.data θ).c S)) ≤ p.δ

theorem priv (θ : World m S) (t : Fin S) (j : Fin m) :
    (p.data θ).u t j = (if (θ (j,t)).1 then 1 else -1) ∧
    (p.data θ).b t j = 3/16 + ((θ (j,t)).2.val : ℝ) / (1024*m) := by
  change u θ t j = _ ∧ b θ t j = _
  simp only [u,b,dif_pos t.isLt,and_self]

theorem center {θ η : World m S} {s : Fin S}
    (h : ∀ t, t < s → ∀ j, θ (j,t) = η (j,t)) (t : ℕ) (ht : t ≤ s.val) :
    (p.data θ).c t = (p.data η).c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hc := ih (by omega)
    let l : Fin S := ⟨t,by omega⟩
    ext j
    have hu : (p.data θ).u t j = (p.data η).u t j := by
      change (p.data θ).u l j = (p.data η).u l j
      rw [(p.priv θ l j).1,(p.priv η l j).1,h l ht]
    rw [Data.moves,Data.moves,hc,hu]
    rfl

theorem private_score (θ : World m S) (s : Fin S) (x : V m) (j : Fin m) :
    (p.data θ).linear x s j 0 =
      raw ((p.data θ).r s) (x j - (p.data θ).c s j) (θ (j,s)) := by
  cases hs : (θ (j,s)).1 <;> simp [Data.linear, Data.sign, Data.offset,
    (p.priv θ s j).1,(p.priv θ s j).2,raw,hs]

def window (s : Fin S) (x : V m) (base : World m S) : Window m :=
  { r := (p.data base).r s
    ξ := (p.data base).r s / (64*m)
    z := fun j => x j - (p.data base).c s j
    hr := (p.data base).hr s
    hl := div_nonneg ((p.data base).hr s).le (by positivity)
    hu := le_rfl }

theorem window_score (x : V m) {s : Fin S} {θ base : World m S}
    (h : ∀ t, t < s → ∀ j, θ (j,t) = base (j,t)) (j : Fin m) :
    (p.data θ).linear x s j 0 =
      raw (p.window s x base).r ((p.window s x base).z j) (θ (j,s)) := by
  rw [p.private_score,p.center h _ le_rfl]
  rfl

theorem matching_terms (θ η : World m S) (x : V m) {s : Fin S}
    (h : ∀ t, t < s → ∀ j, θ (j,t) = η (j,t))
    (t : Fin S) (ht : t ≤ s) (j : Fin m) (l : Fin 3)
    (hj : l ≠ 0 ∨ θ (j,t) = η (j,t)) :
    let a : Index m S := some (t,j,l)
    (p.data θ).raw S x a = (p.data η).raw S x a ∧
    (p.data θ).W S a = (p.data η).W S a ∧
    (p.data θ).rawSlope S x a = (p.data η).rawSlope S x a := by
  have hc := p.center h t ht
  have hso : (p.data θ).sign t j l = (p.data η).sign t j l ∧
      (p.data θ).offset t j l = (p.data η).offset t j l := by
    rcases hj with hne | he
    · simp [Data.sign,Data.offset,hne]
    · simp only [Data.sign,Data.offset,(p.priv θ t j).1,(p.priv η t j).1,
        (p.priv θ t j).2,(p.priv η t j).2,he,and_self]
  simp only [Data.raw,Data.H,Data.linear,Data.rawSlope,hc,hso.1,hso.2]
  exact ⟨rfl,rfl,rfl⟩

theorem masks : Masks p.oracle := by
  intro s x base
  refine ⟨p.window s x base,?_⟩
  intro θ η hθ hη k hkeq hlo hmask
  have h : ∀ t, t < s → ∀ j, θ (j,t) = η (j,t) :=
    fun t ht j => (hθ t ht j).trans (hη t ht j).symm
  have hk : (p.data θ).linear x s k 0 = (p.data η).linear x s k 0 := by
    rw [p.window_score x hθ,p.window_score x hη,hkeq]
  have hdk : 3*(p.data θ).r s/16 ≤ (p.data θ).linear x s k 0 := by
    rw [p.window_score x hθ]
    exact hlo
  have hek : 3*(p.data η).r s/16 ≤ (p.data η).linear x s k 0 := by
    rw [← hk]
    exact hdk
  have hgap := (p.data θ).stopping_gap x s k hdk (p.levels s)
  refine ⟨?_,not_le_of_gt hgap⟩
  suffices hh : (p.data θ).objective S x = (p.data η).objective S x ∧
      (p.data θ).grad S x = (p.data η).grad S x from Prod.ext hh.1 hh.2
  apply common_answer _ _ x s k hdk hek
  rintro (_|⟨t,j,l⟩)
  · exact ⟨Iff.rfl,fun hfalse => False.elim hfalse⟩
  rcases lt_trichotomy t s with hlt | he | hgt
  · have hh : t.val < s.val := hlt
    exact ⟨iff_of_true (Or.inl hh) (Or.inl hh),
      fun _ => p.matching_terms θ η x h t hlt.le j l (Or.inr (h t hlt j))⟩
  · subst t
    by_cases hl : l ≠ 0
    · exact ⟨iff_of_true (Or.inr ⟨rfl,Or.inl hl⟩) (Or.inr ⟨rfl,Or.inl hl⟩),
        fun _ => p.matching_terms θ η x h s le_rfl j l (Or.inl hl)⟩
    have hl0 := of_not_not hl
    subst l
    by_cases hj : θ (j,s) = η (j,s)
    · refine ⟨?_,fun _ => p.matching_terms θ η x h s le_rfl j 0 (Or.inr hj)⟩
      simp only [Data.visible,Data.band,p.window_score x hθ,p.window_score x hη,hkeq,hj]
      exact Iff.rfl
    · obtain ⟨hlθ,hlη⟩ := hmask j hj
      have auxθ : (p.data θ).linear x s j 0 <
          (p.data θ).linear x s k 0 - (p.data θ).weight s / (p.data θ).a s := by
        rw [Data.band,p.window_score x hθ,p.window_score x hθ]
        exact hlθ
      have auxη : (p.data η).linear x s j 0 <
          (p.data η).linear x s k 0 - (p.data η).weight s / (p.data η).a s := by
        rw [Data.band,p.window_score x hη,p.window_score x hη,← hkeq]
        exact hlη
      simp [Data.visible,not_le_of_gt auxθ,not_le_of_gt auxη]
  · have hh : s.val < t.val := hgt
    simp [Data.visible,not_lt_of_ge hh.le,ne_of_gt hh]

theorem padded_masks (q : ℕ) : Masks (p.paddedOracle q) := by
  intro s x base
  obtain ⟨w,hw⟩ := p.masks s x.fst base
  refine ⟨w,?_⟩
  intro θ η hθ hη k hk hlo hmask
  obtain ⟨he,hg⟩ := hw θ η hθ hη k hk hlo hmask
  have hv : (p.data θ).objective S x.fst = (p.data η).objective S x.fst :=
    congrArg Prod.fst he
  have hgr : (p.data θ).grad S x.fst = (p.data η).grad S x.fst :=
    congrArg Prod.snd he
  constructor
  · simp only [paddedOracle,Data.padded,Data.paddedGrad,hv,hgr]
    rfl
  · exact fun h => hg (((p.data θ).pad_gap S q x).trans h)

/-- No tree or local oracle screening premise remains in this theorem.
It applies to the actual exact value/gradient oracle, with q spare
coordinates, and an arbitrary measurable external tape. -/
theorem query_bound {Ω H : Type*} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ν] (q : ℕ)
    (P : Ω → Policy (Data.Full m q) (ℝ × Data.Full m q) H) (h : Ω → H)
    (A : World m S → Set Ω) (C : World m S → Ω → ℝ) (Q : ℝ)
    (ha : ∀ θ, MeasurableSet (A θ)) (hc : ∀ θ, MeasureTheory.Integrable (C θ) ν)
    (hs : ∀ θ, 2 / 3 ≤ ν.real (A θ)) (hq : ∀ θ, (∫ ω, C θ ω ∂ν) ≤ Q)
    (hr : ∀ θ, ∀ᵐ ω ∂ν, Outcome (p.paddedOracle q) (P ω) θ (h ω)
      ((A θ).indicator (1 : Ω → ℝ) ω) (C θ ω)) :
    (m : ℝ) * S ≤ 45 * (1 + Q) := by
  haveI : Nonempty (World m S) := ⟨fun _ => (true,⟨0,by have := p.hm; omega⟩)⟩
  have exp := experiment p.hm (screening_of_masks p.hm (p.padded_masks q))
    P h A C Q ha hc hs hq hr
  exact Tree.tape_query_lower_bound p.hm A C Q ha hc hs hq exp.simulation

end Parameters
end Feasibility.Disclosure.Simulation
