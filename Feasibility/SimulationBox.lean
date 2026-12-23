import Feasibility.Separation
/-! # Public wall tests and the containing-box model -/
noncomputable section
namespace Feasibility.Separation.Box
open Edges Finset MeasureTheory
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {R r : ℝ} {I : Type*} [LinearOrder I] [Fintype I]

def inside (R : ℝ) (x : E n) : Prop := ∀ i, |x i| ≤ R

def face (j : Idx n 2) : E n :=
  EuclideanSpace.single (ofLex j).2 (if (ofLex j).1 = 0 then 1 else -1)

theorem faces (R : ℝ) (x : E n) : inside R x ↔ ∀ j, -R ≤ ⟪face j,x⟫ := by
  constructor
  · intro h j
    have := abs_le.mp (h (ofLex j).2)
    simp only [face,EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial]
    split <;> linarith
  · intro h i
    have hl := h (toLex (0,i))
    have hr := h (toLex (1,i))
    simp [face,EuclideanSpace.inner_single_left] at hl hr
    rw [abs_le]
    constructor <;> linarith

def failed (R : ℝ) (x : E n) := univ.filter (fun j => ⟪face j,x⟫ < -R)
def wall (R : ℝ) (x : E n) := (Tests.first (failed R x)).map face

theorem pass (R : ℝ) (x : E n) : wall R x = none ↔ inside R x := by
  rw [faces]
  simp only [wall,Option.map_eq_none_iff, Tests.first]
  split
  next h =>
    obtain ⟨j,hj⟩ := h
    exact iff_of_false (by simp) fun hs => not_lt_of_ge (hs j) (mem_filter.mp hj).2
  next h =>
    exact iff_of_true rfl fun i => le_of_not_gt fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem measurable_wall (R : ℝ) (U : Set (Option (E n))) :
    MeasurableSet[borel (E n)] ((wall R) ⁻¹' U) := by
  letI : MeasurableSpace (E n) := borel (E n)
  letI : BorelSpace (E n) := ⟨rfl⟩
  have hb (j : Idx n 2) : MeasurableSet {x : E n | j ∈ failed R x} := by
    simp only [failed,mem_filter,mem_univ,true_and]
    exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hf (s : Finset (Idx n 2)) : MeasurableSet {x : E n | failed R x = s} := by
    have e : {x : E n | failed R x = s} = ⋂ j, {x : E n | j ∈ failed R x ↔ j ∈ s} := by
      ext x
      simp only [Set.mem_setOf, Set.mem_iInter, Finset.ext_iff]
    rw [e]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ∈ s
    · simpa only [hj, iff_true] using hb j
    · simp only [hj, iff_false]
      exact (hb j).compl
  have e : (wall R : E n → Option (E n)) ⁻¹' U =
      ⋃ s ∈ {s : Finset (Idx n 2) | (Tests.first s).map face ∈ U},
        {x : E n | failed R x = s} := by
    ext x
    simp [wall]
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun s _ => hf s)

/-- The box walls are public and checked before any private threshold. -/
def bounded (R : ℝ) (T : Tests I (E n)) (w : World I) (x : E n) : Option (E n) :=
  if wall R x = none then T.oracle w x else wall R x

theorem accepts (R : ℝ) (T : Tests I (E n)) (w : World I) (x : E n) :
    bounded R T w x = none ↔ inside R x ∧ x ∈ T.region w := by
  rw [← pass,← T.accepts,bounded]
  split <;> simp [*]

theorem charged (R : ℝ) (T : Tests I (E n)) : Charging (bounded R T) T.charge := by
  constructor
  intro w i x h h'
  obtain ⟨a,ha,hb⟩ := T.charging.shared w i x h h'
  cases hs : wall R x with
  | none => exact ⟨a,by simp [bounded,hs,ha],by simp [bounded,hs,hb]⟩
  | some b => exact ⟨b,by simp [bounded,hs],by simp [bounded,hs]⟩

/-- Promised feasible inputs in the box model. -/
structure Valid (R r : ℝ) (o : E n → Option (E n)) : Prop where
  convex : Convex ℝ {x | o x = none}
  box : ∀ x, o x = none → inside R x
  ball : ∃ c, ∀ x, ‖x - c‖ ≤ r → o x = none
  reject : ∀ x a, o x = some a → ‖a‖ = 1 ∧ ∀ y, o y = none → 0 ≤ ⟪a,y-x⟫
  measurable : ∀ U, MeasurableSet[borel (E n)] (o ⁻¹' U)

theorem valid (T : Tests I (E n)) (w : World I) (c : E n)
    (hc : inside (R-r) c) (hb : ∀ x, ‖x-c‖ ≤ r → x ∈ T.region w) :
    Valid R r (bounded R T w) := by
  refine ⟨?_,fun x h => ((accepts R T w x).mp h).1,⟨c,?_⟩,?_,?_⟩
  · intro x hx y hy a b ha hb' hab
    obtain ⟨hx',ht⟩ := (accepts _ _ _ _).mp hx
    obtain ⟨hy',hu⟩ := (accepts _ _ _ _).mp hy
    refine (accepts _ _ _ _).mpr ⟨(faces _ _).mpr ?_,T.convex w ht hu ha hb' hab⟩
    intro j
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ((faces _ _).mp hx' j) ha)
      (mul_le_mul_of_nonneg_left ((faces _ _).mp hy' j) hb'))
    rw [← add_mul,hab,one_mul]
  · intro x hx
    refine (accepts _ _ _ _).mpr ⟨?_,hb _ hx⟩
    intro i
    have hu := (PiLp.norm_apply_le (x-c) i).trans hx
    rw [PiLp.sub_apply,Real.norm_eq_abs] at hu
    have he := abs_add_le (x i - c i) (c i)
    rw [sub_add_cancel] at he
    linarith only [hu,hc i,he]
  · intro x a h
    rw [bounded] at h
    split at h
    · obtain ⟨hu,hh⟩ := T.separates _ _ _ h
      exact ⟨hu,fun y hy => (hh y ((accepts _ _ _ _).mp hy).2).le⟩
    · obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
      have hh := (mem_filter.mp (Tests.first_iff.mp hj).1).2
      refine ⟨?_,fun y hy => ?_⟩
      · rw [face,EuclideanSpace.norm_single]
        split <;> simp
      · rw [inner_sub_right]
        exact sub_nonneg.mpr (hh.le.trans ((faces _ _).mp ((accepts _ _ _ _).mp hy).1 j))
  · intro U
    letI : MeasurableSpace (E n) := borel (E n)
    letI : BorelSpace (E n) := ⟨rfl⟩
    have h : MeasurableSet {x : E n | wall R x = none} := measurable_wall R {none}
    have he : bounded R T w ⁻¹' U =
        ({x | wall R x = none} ∩ (T.oracle w ⁻¹' U)) ∪
        ({x | wall R x = none}ᶜ ∩ (wall R ⁻¹' U)) := by
      ext x
      by_cases hw : wall R x = none <;> simp [bounded,hw]
    rw [he]
    exact (h.inter (T.fibers w U)).union (h.compl.inter (measurable_wall R U))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : ℝ} {p : Ω → Program (E n)}

def Solves (μ : Measure Ω) (p : Ω → Program (E n)) (R r Q : ℝ) : Prop :=
  ∀ o, Valid R r o → ∃ (A : Set Ω) (N : Ω → ℕ),
    MeasurableSet A ∧ Integrable (fun ω => (N ω : ℝ)) μ ∧ 2/3 ≤ μ.real A ∧
    (∫ ω, (N ω : ℝ) ∂μ) ≤ Q ∧ (∀ᵐ ω ∂μ, ω ∈ A → Wins o (p ω) [] (N ω))

theorem count (T : Tests I (E n)) (c : World I → E n)
    (hc : ∀ w, inside (R-r) (c w)) (hb : ∀ w x, ‖x-c w‖ ≤ r → x ∈ T.region w)
    (hp : Solves μ p R r Q) : (Fintype.card I : ℝ) ≤ 6*(1+Q) := by
  choose A N hA hN hs hq hu using fun w : World I =>
    hp (bounded R T w) (valid T w (c w) (hc w) (hb w))
  exact randomized (charged R T) (fun ω => follow (p ω)) A N Q hA hN hs hq
    (fun w => by
      filter_upwards [hu w] with ω ho
      exact fun ha => hit_of_wins [] (ho ha))

theorem large_count (hr : 0 < r) (S : ℕ) (hS : r*4^S ≤ R-r) (hp : Solves μ p R r Q) :
    (n:ℝ)*S ≤ 6*(1+Q) := by
  let e := Function.Embedding.refl (Fin n)
  have hc (w : Bits n S) : inside (R-r) (center e r w) := by
    intro i
    change |center e r w (e i)| ≤ R-r
    rw [center_eval]
    have hn := nested hr w i (Nat.zero_le S) le_rfl
    simp only [mid,sub_zero,radius,Nat.sub_self,pow_zero,mul_one,Nat.sub_zero] at hn
    linarith
  have hh := count (tests e hr S) (center e r) hc (fun w x => ball e hr w x) hp
  simpa only [Idx,Fintype.card_lex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    mul_comm (S:ℝ)] using hh

open Profile

theorem large (hr : 0 < r) (h : 4 ≤ (R-r)/r) (hp : Solves μ p R r Q) (hQ : 0 ≤ Q) :
    1 + (n:ℝ) * Real.log (1 + ((R-r)/r)^2) ≤ 193*(1+Q) := by
  let a := (R-r)/r
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ)<4)
  have hex : ∃ t : ℕ, a < 4^t := ⟨l,hl⟩
  let S := Nat.find hex - 1
  have hF : a < 4^Nat.find hex := Nat.find_spec hex
  have hf : 1 < Nat.find hex := by
    by_contra! h'
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h'
    rw [pow_one] at hh
    exact (not_lt_of_ge h) (hF.trans_le hh)
  have hs : 1 ≤ S := by unfold S; omega
  have hs' : (1:ℝ) ≤ S := by exact_mod_cast hs
  have hlo : (4:ℝ)^S ≤ a := le_of_not_gt (Nat.find_min hex (by unfold S; omega))
  have hc := large_count hr S ((mul_comm _ _).trans_le ((le_div_iff₀ hr).mp hlo)) hp
  rw [show Nat.find hex = S+1 by unfold S; omega] at hF
  have hu : a^2 ≤ (16:ℝ)^(S+1) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ a from le_trans (by norm_num) h) hF.le 2
    rwa [← pow_mul,mul_comm (S+1),pow_mul,show (4:ℝ)^2=16 by norm_num] at hh
  have hlog := Real.log_le_log (by positivity : 0 < 1+a^2)
      (show 1+a^2 ≤ 2*16^(S+1) by linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤16) (n:=S+1)])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one] at hlog
  have h16 : Real.log 16 ≤ 15 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h' : Real.log (1+a^2) ≤ 32*S := by
    linarith [mul_le_mul_of_nonneg_left h16 (by positivity : 0 ≤ (S:ℝ)+1)]
  change 1 + (n:ℝ) * Real.log (1+a^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) n),hc,hQ]

end Feasibility.Separation.Box
