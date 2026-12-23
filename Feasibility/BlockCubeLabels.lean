import Feasibility.BlockCubeTrace
import Feasibility.BlockCubePlane
import Feasibility.BlockCubeCounts

/-!
# Finite oracle labels and exact replay semantics

Every old reply is named by one slot of the prior table. Every new
reply is named by its menu tag. A pair of different labels requires
the corresponding query points to be different. Thus repeated queries
need no new names, and the only collision guards are disequalities.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open FixedReplay BlockWitness

variable {X S : Type*} {d n k m q l : ℕ}

abbrev Slots (X : Type*) (k : ℕ) := Fin k → Option (X × Cut X)

def Enumerates (A : Slots X k) (U : Table X) :=
  ∀ w c, U w = some c ↔ ∃ i, A i = some (w,c)

theorem enumerate {U : Table X} (hu : Small U k) : ∃ A : Slots X k, Enumerates A U := by
  classical
  obtain ⟨L,hL,ht⟩ := hu
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card L ≤ Fintype.card (Fin k) by simpa using hL)
  let f : ↥L → Option (X × Cut X) := fun x => (U x.val).map (fun c => (x.val,c))
  let A := Function.extend e f (fun _ => none)
  have ha (x : L) : A (e x) = f x := e.injective.extend_apply _ _ _
  refine ⟨A,fun w c => ⟨?_,?_⟩⟩
  · intro hw
    refine ⟨e ⟨w,ht w c hw⟩,?_⟩
    rw [ha]
    simp [f,hw]
  · rintro ⟨i,hi⟩
    by_cases hx : ∃ x, e x = i
    · obtain ⟨x,rfl⟩ := hx
      rw [ha] at hi
      unfold f at hi
      cases he : U x.val with
      | none => simp [he] at hi
      | some v =>
        rw [he] at hi
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hi)
        exact he
    · unfold A at hi
      rw [Function.extend_apply' _ _ _ hx] at hi
      contradiction

abbrev Label (d k : ℕ) := Fin k ⊕ Tag d

theorem label_card (d k : ℕ) : Fintype.card (Label d k) = k + (4*d+1) := by
  unfold Label
  rw [Fintype.card_sum,Fintype.card_fin,tag_count]

theorem label_bound {ℓ : ℝ} :
    Fintype.card (Label d (Cube.tableSize d q ℓ)) ≤ 4*Cube.alphabet d q ℓ := by
  rw [label_card,Cube.alphabet]
  omega

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def Entry (A : Slots X k) (M : Tag d → Cut X) (w : X) (c : Cut X) : Label d k → Prop
  | .inl i => A i = some (w,c)
  | .inr j => c = M j ∧ Reject c w ∧ ∀ i v a, A i = some (v,a) → w ≠ v

def Checked (A : Slots X k) (M : Tag d → Cut X) (J : Fin q → Label d k)
    (W : ℕ → X) (C : ℕ → Cut X) (l : ℕ) :=
  (∀ i : Fin q, i.val < l → Entry A M (W i) (C i) (J i)) ∧
  (∀ i j : Fin q, i.val < l → j.val < l → J i ≠ J j → W i ≠ W j)

def Accepted (step : S → Action X S) (start : S) (m : ℕ) (A : Slots X k)
    (M : Tag d → Cut X) (J : Fin q → Label d k) :=
  ∃ W C l, l ≤ q ∧ Finished step start m q W C l ∧ Checked A M J W C l

def Uses (U T : Table X) (M : Tag d → Cut X) :=
  Extends U T ∧ ∀ w c, U w = some c → T w = some c ∨ (Reject c w ∧ ∃ j, c = M j)

variable {A : Slots X k} {M : Tag d → Cut X} {J : Fin q → Label d k}
  {U T : Table X} {W : ℕ → X} {C : ℕ → Cut X}

theorem Uses.labels (hu : Uses U T M) (ha : Enumerates A T) :
    ∃ F : X → Label d k, ∀ w c, U w = some c → Entry A M w c (F w) := by
  have aux (w : X) : ∃ j : Label d k, ∀ c, U w = some c → Entry A M w c j := by
    cases he : U w with
    | none => exact ⟨.inr none,by simp⟩
    | some c =>
      by_cases ht : T w = some c
      · obtain ⟨i,hi⟩ := (ha w c).mp ht
        exact ⟨.inl i,fun a h => by cases Option.some.inj h; exact hi⟩
      · obtain ⟨hr,j,hj⟩ := (hu.2 w c he).resolve_left ht
        refine ⟨.inr j,?_⟩
        intro z hz
        cases Option.some.inj hz
        refine ⟨hj,hr,?_⟩
        rintro i v a hi rfl
        have hw := (ha w a).mpr ⟨i,hi⟩
        exact ht ((Option.some.inj ((hu.1 w a hw).symm.trans he)) ▸ hw)
  choose F hF using aux
  exact ⟨F,hF⟩

theorem Uses.checked (hu : Uses U T M) (ha : Enumerates A T) (hm : Matches U W C l)
    (q : ℕ) : ∃ J : Fin q → Label d k, Checked A M J W C l := by
  obtain ⟨F,hF⟩ := hu.labels ha
  exact ⟨fun i => F (W i),fun i hi => hF _ _ (hm _ hi),
    fun i j _ _ hij he => hij (congrArg F he)⟩

theorem Checked.unique (hc : Checked A M J W C l)
    (i j : Fin q) (hi : i.val < l) (hj : j.val < l) (he : W i = W j) : C i = C j := by
  have h₁ := hc.1 i hi
  have h₂ := hc.1 j hj
  have h : J i = J j := by_contra fun hn => hc.2 i j hi hj hn he
  rw [h,he] at h₁
  cases hj : J j with
  | inl u =>
    rw [hj] at h₁ h₂
    exact (Prod.mk.inj (Option.some.inj (h₁.symm.trans h₂))).2
  | inr v =>
    rw [hj] at h₁ h₂
    exact h₁.1.trans h₂.1.symm

theorem Checked.table (hc : Checked A M J W C l) (ha : Enumerates A T) (hl : l ≤ q) :
    ∃ U, Uses U T M ∧ Matches U W C l := by
  classical
  let hit (w : X) := ∃ i : Fin q, i.val < l ∧ W i = w
  let U : Table X := fun w => if h : hit w then some (C h.choose) else T w
  have fresh (w c) (h : U w = some c) : T w = some c ∨
      (Reject c w ∧ (∃ j, c = M j) ∧ T w = none) := by
    by_cases hw : hit w
    · obtain ⟨hi,he⟩ := hw.choose_spec
      have e : C hw.choose = c := Option.some.inj ((dif_pos hw).symm.trans h)
      have hr := hc.1 _ hi
      rw [e,he] at hr
      cases hj : J hw.choose with
      | inl i =>
        rw [hj] at hr
        exact .inl ((ha w c).mpr ⟨i,hr⟩)
      | inr j =>
        rw [hj] at hr
        refine .inr ⟨hr.2.1,⟨j,hr.1⟩,?_⟩
        cases ht : T w with
        | none => rfl
        | some a =>
          obtain ⟨i,hi'⟩ := (ha w a).mp ht
          exact (hr.2.2 i w a hi' rfl).elim
    · exact .inl ((dif_neg hw).symm.trans h)
  refine ⟨U,⟨?_,?_⟩,?_⟩
  · intro w c hw
    by_cases h : hit w
    · have hu : U w = some (C h.choose) := dif_pos h
      obtain hh | hh := fresh _ _ hu
      · exact hu.trans (hh.symm.trans hw)
      · rw [hw] at hh; exact (Option.some_ne_none _ hh.2.2).elim
    · exact (dif_neg h).trans hw
  · intro w c hw
    exact (fresh w c hw).imp_right fun h => ⟨h.1,h.2.1⟩
  · intro i hi
    let j : Fin q := ⟨i,hi.trans_le hl⟩
    have h : hit (W i) := ⟨j,hi,rfl⟩
    have hu : U (W i) = some (C h.choose) := dif_pos h
    exact hu.trans (congrArg some (hc.unique h.choose j h.choose_spec.1 hi h.choose_spec.2))

theorem replay_iff {step : S → Action (Vec n) S} {R : Request d (Vec n) S}
    {h : 2*d ≤ n} {T : Mat d} {ℓ : ℝ} {A : Slots (Vec n) k}
    (ha : Enumerates A R.table) (b z : Vec d) :
    Replay step h T ℓ q R b z ↔
      ∃ J : Fin q → Label d k, Accepted step R.state (d*q) A
        (menu h T ℓ b z (centroid R.body)) J := by
  constructor
  · rintro ⟨U,t,a,f,he,hu,hr,ha',hf,hstop⟩
    have hh : Uses U R.table (menu h T ℓ b z (centroid R.body)) := ⟨he,hu⟩
    obtain ⟨W,C,l,hl,ht,hm⟩ := finished_of_recorded hr ha' hf hstop
    obtain ⟨J,hc⟩ := hh.checked ha hm q
    exact ⟨J,W,C,l,hl,ht,hc⟩
  · rintro ⟨J,W,C,l,hl,ht,hc⟩
    obtain ⟨U,hu,hm⟩ := hc.table ha hl
    obtain ⟨t,a,f,hr⟩ := ht.recorded hm
    exact ⟨U,t,a,f,hu.1,hu.2,hr⟩

end Feasibility.Survivors.Trial
