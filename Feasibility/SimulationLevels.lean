import Feasibility.Simulation

/-!
# Sequential levels and geometric stopping conditions

The local simulation hypothesis follows from a pointwise screening
property. It suffices that two inputs agreeing before the current level
produce the same answer when only strictly screened private terms differ.
-/
noncomputable section
namespace Feasibility.Disclosure.Simulation
open Finset
open scoped Classical
variable {m S : ℕ} {X Y : Type*}

def raw (r z : ℝ) (a : Pair m) : ℝ :=
  (if a.1 then z else -z) + (3/16 + (a.2.val : ℝ) / (1024 * m)) * r

/-- All levels before the first active one are fixed. The remaining
levels are full. A continuation within a query must start fresh. -/
structure Pending (B : Box m S) (free : Bool) : Prop where
  large : ∀ j, (B j).card ≠ 1 → 96*m < (B j).card
  future : ∀ s i, (B (i,s)).card ≠ 1 → ∀ t, s < t → ∀ j, B (j,t) = univ
  whole : free = true → ∀ s i, (B (i,s)).card ≠ 1 → ∀ j, B (j,s) = univ

structure First (B : Box m S) (s : Fin S) : Prop where
  exists_hidden : ∃ i, (B (i,s)).card ≠ 1
  past : ∀ t, t < s → ∀ j, (B (j,t)).card = 1

structure Window (m : ℕ) where
  r : ℝ
  ξ : ℝ
  z : Fin m → ℝ
  hr : 0 < r
  hl : 0 ≤ ξ
  hu : ξ ≤ r / (64*m)

/-- A sufficient geometric condition on the oracle. The displacement
vector and width may depend on the input prefix and the query. -/
def Masks (O : Oracle m S X Y) : Prop :=
  ∀ (s : Fin S) (x : X) (base : World m S), ∃ w : Window m,
    ∀ θ η : World m S,
    (∀ t, t < s → ∀ j, θ (j,t) = base (j,t)) →
    (∀ t, t < s → ∀ j, η (j,t) = base (j,t)) →
    ∀ k : Fin m, θ (k,s) = η (k,s) →
    3*w.r/16 ≤ raw w.r (w.z k) (θ (k,s)) →
    (∀ j, θ (j,s) ≠ η (j,s) →
      raw w.r (w.z j) (θ (j,s)) < raw w.r (w.z k) (θ (k,s)) - w.ξ ∧
      raw w.r (w.z j) (η (j,s)) < raw w.r (w.z k) (θ (k,s)) - w.ξ) →
    O.reply θ x = O.reply η x ∧ ¬ O.good θ x

def enum {α : Type*} (T : Finset α) : Fin T.card ↪ α :=
  T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem enum_mem {α : Type*} (T : Finset α) (i) : enum T i ∈ T :=
  (T.equivFin.symm i).property

theorem enum_range {α : Type*} (T : Finset α) : univ.map (enum T) = T := by
  ext a
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact enum_mem T i
  · intro h
    refine mem_map.mpr ⟨T.equivFin ⟨a,h⟩,mem_univ _,?_⟩
    exact congrArg Subtype.val (T.equivFin.symm_apply_apply ⟨a,h⟩)

variable {B : Box m S} {free : Bool} {s : Fin S}

structure AtLevel (d : Slice B) (s : Fin S) : Prop where
  level : ∀ i, (d.e i).2 = s
  covers : ∀ j, (B (j,s)).card ≠ 1 → ∃ i, d.e i = (j,s)

structure Fits (d : Slice B) (w : Window m) : Prop where
  scaled : d.v.Scaled w.r w.ξ (fun i => w.z (d.e i).1)
  atom : ∀ i a, d.v.raw w.r (fun j => w.z (d.e j).1) i a =
      raw w.r (w.z (d.e i).1) (d.encode i a)

theorem build_slice (hm : 0 < m) (p : Pending B free) (f : First B s) (w : Window m) :
    ∃ d : Slice B, AtLevel d s ∧ Fits d w ∧ (free = true → d.v.fresh) := by
  let T := univ.filter (fun j => (B (j,s)).card ≠ 1)
  have he (i) : (B (enum T i,s)).card ≠ 1 := (mem_filter.mp (enum_mem T i)).2
  obtain ⟨j,hj⟩ := f.exists_hidden
  have ht : 0 < T.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let v : Visit := {
    m := m
    pos := hm
    n := T.card
    count := by simpa using card_le_univ T
    size := fun i => (B (enum T i,s)).card
    large := fun i => p.large _ (he i)
    atom := fun i => enum (B (enum T i,s))
    shift := fun _ _ => 0
    width := 0
    wlo := le_rfl
    whi := by norm_num }
  let z : v.I → ℝ := fun i => w.z (enum T i)
  let d : Slice B := {
    v := v.requery w.r w.ξ z w.hr w.hl w.hu
    dim := rfl
    active := ht
    e := ⟨fun i => (enum T i,s),fun _ _ h => (enum T).injective (congrArg Prod.fst h)⟩
    encode := v.atom
    cover := fun i => (enum_range _).symm }
  refine ⟨d, ⟨fun _ => rfl,?_⟩,
    ⟨v.requery_scaled w.hr w.hl w.hu, fun _ _ => rfl⟩, ?_⟩
  · intro l hl
    have hl' : l ∈ univ.map (enum T) := by
      rw [enum_range]
      exact mem_filter.mpr ⟨mem_univ _,hl⟩
    obtain ⟨i,_,hi⟩ := mem_map.mp hl'
    exact ⟨i,congrArg (fun a => (a,s)) hi⟩
  · intro h
    have hu (i) : (B (i,s)).card = 128*m := by
      rw [p.whole h s j hj]
      exact congrFun (initial_sizes (m := m) (S := S)) (i,s)
    constructor
    · change T.card = m
      have ht' : T = univ := by
        ext i
        simp only [T,mem_filter,mem_univ,true_and,hu,iff_true]
        omega
      simp [ht']
    · exact fun i => hu _

namespace AtLevel
variable {d : Slice B} (a : AtLevel d s)
include a

theorem key (i : d.v.I) : d.e i = ((d.e i).1,s) := Prod.ext rfl (a.level i)

theorem unchanged (ω : d.v.World) {t : Fin S} (ht : t ≠ s) (j : Fin m) :
    d.next ω (j,t) = B (j,t) :=
  d.next_fixed ω (fun i e => ht ((congrArg Prod.snd e).symm.trans (a.level i)))

theorem passed (ω : d.v.World) (hf : d.v.favorable) (hp : d.v.passes ω) (j : Fin m) :
    (d.next ω (j,s)).card = 1 := by
  by_cases h : ∃ i, d.e i = (j,s)
  · obtain ⟨i,hi⟩ := h
    rw [← hi,d.next_key,card_map,Visit.after,if_pos (d.v.pass_seen hf hp i),card_singleton]
  · rw [d.next_fixed ω (not_exists.mp h)]
    exact of_not_not (fun he => h (a.covers j he))

theorem pending (p : Pending B free) (f : First B s) (hf : d.v.favorable) (ω : d.v.World) :
    Pending (d.next ω) (decide (d.v.passes ω)) := by
  have hold (j) (hj : (d.next ω j).card ≠ 1) : (B j).card ≠ 1 := by
    by_cases h : ∃ i, d.e i = j
    · obtain ⟨i,rfl⟩ := h
      have ht : (B (d.e i)).card = d.v.size i := (d.update ω).old i
      have := d.v.pos
      have := d.v.large i
      omega
    · rwa [← d.next_fixed ω (not_exists.mp h)]
  have he (t : Fin S) (i) (hi : (d.next ω (i,t)).card ≠ 1) : s ≤ t :=
    le_of_not_gt (fun h => hold _ hi (f.past t h i))
  have whole (h : decide (d.v.passes ω) = true) (t : Fin S) (i)
      (hi : (d.next ω (i,t)).card ≠ 1) (j : Fin m) :
      d.next ω (j,t) = univ := by
    have hn : t ≠ s := by
      rintro rfl
      exact hi (a.passed ω hf (of_decide_eq_true h) i)
    obtain ⟨k,hk⟩ := f.exists_hidden
    rw [a.unchanged ω hn,p.future s k hk t (lt_of_le_of_ne (he t i hi) hn.symm)]
  refine ⟨?_,?_,whole⟩
  · intro j hj
    by_cases h : ∃ i, d.e i = j
    · obtain ⟨i,rfl⟩ := h
      rw [d.next_key,card_map] at hj ⊢
      rw [show 96*m = 96*d.v.m by rw [d.dim]]
      apply d.v.after_large
      intro hx
      exact hj (by rw [Visit.after,if_pos hx,card_singleton])
    · rw [d.next_fixed ω (not_exists.mp h)]
      exact p.large _ (hold _ hj)
  · intro t i hi u htu j
    rw [a.unchanged ω (ne_of_gt ((he t i hi).trans_lt htu))]
    exact p.future t i (hold _ hi) u htu j

end AtLevel

theorem equal_known {θ η : World m S} (ht : θ ∈ worlds B) (he : η ∈ worlds B)
    {j : Key m S} (h : (B j).card = 1) : θ j = η j := by
  obtain ⟨a,ha⟩ := card_eq_one.mp h
  have ht' := Fintype.mem_piFinset.mp ht j
  have he' := Fintype.mem_piFinset.mp he j
  rw [ha,mem_singleton] at ht' he'
  exact ht'.trans he'.symm

/-- Every input in the updated box shares the same stopping witness
and is strictly screened on every coordinate still unknown. -/
theorem witness {d : Slice B} {w : Window m} (a : AtLevel d s) (h : Fits d w)
    (ω : d.v.World) (hp : ¬d.v.passes ω) :
    ∃ (k : Fin m) (b : Pair m), 3*w.r/16 ≤ raw w.r (w.z k) b ∧
      ∀ θ ∈ worlds (d.next ω), θ (k,s) = b ∧
        ∀ j, (d.next ω (j,s)).card ≠ 1 →
          raw w.r (w.z j) (θ (j,s)) < raw w.r (w.z k) b - w.ξ := by
  obtain ⟨k,hk,hlo,hmax,_⟩ := d.v.stop_witness h.scaled ω hp
  refine ⟨(d.e k).1,d.encode k (ω k),by rw [← h.atom]; exact hlo,?_⟩
  intro θ hθ
  have hb : θ ∈ worlds B := Fintype.piFinset_subset _ _ (d.subset ω) hθ
  obtain ⟨τ,ht⟩ := d.restrict hb
  have hh := (d.fiber hb ht ω).mp hθ
  have he : ω k = τ k := (hh.1 k).2 ((hh.1 k).1.mpr hk)
  constructor
  · rw [← a.key k, ← ht,he]
  intro j hj
  have hx : (B (j,s)).card ≠ 1 := by
    intro he'
    have hne := Fintype.piFinset_nonempty.mp (show (worlds (d.next ω)).Nonempty from
      ⟨θ,hθ⟩) (j,s)
    have := card_pos.mpr hne
    have := card_le_card (d.subset ω (j,s))
    omega
  obtain ⟨i,hi⟩ := a.covers j hx
  have hu : ¬d.v.seen ω i := by
    intro hv
    exact hj (by rw [←hi,d.next_key,card_map,Visit.after,if_pos hv,card_singleton])
  have ht' : ¬d.v.passes τ := by
    rw [d.v.raw_pass h.scaled]
    intro ht'
    exact (not_lt_of_ge hlo) (by rw [he]; exact ht' k)
  obtain ⟨l,hl,_,_,hlow⟩ := d.v.stop_witness h.scaled τ ht'
  have hu' := hlow i (mt (d.v.seen_same hh.1 i).mp hu)
  rw [← (hh.1 l).2 hl] at hu'
  have hi' : (d.e i).1 = j := congrArg Prod.fst hi
  rw [← hi,← ht,← hi',← h.atom,← h.atom]
  exact hu'.trans_le (sub_le_sub_right (hmax l) _)

theorem first_exists (h : ¬ (∀ j, sizes B j = 1)) : ∃ s, First B s := by
  let U := univ.filter (fun t => ∃ j, (B (j,t)).card ≠ 1)
  obtain ⟨⟨j,t⟩,hj⟩ := not_forall.mp h
  have hu : U.Nonempty := ⟨t,mem_filter.mpr ⟨mem_univ _,j,hj⟩⟩
  refine ⟨U.min' hu,(mem_filter.mp (min'_mem _ hu)).2,?_⟩
  intro u hu' i
  by_contra hn
  exact (not_le_of_gt hu') (min'_le _ u (mem_filter.mpr ⟨mem_univ _,i,hn⟩))

variable {O : Oracle m S X Y}

/-- Build the invariant and introduce a visit at the first unfinished
level. All later levels remain fresh, even after a partial disclosure. -/
def screening_of_masks (hm : 0 < m) (ho : Masks O) : Screening O where
  invariant := Pending
  start := by
    refine ⟨fun j _ => ?_,fun _ _ _ _ _ _ => rfl,by simp⟩
    change 96*m < sizes (initial m S) j
    rw [initial_sizes]
    change 96*m < 128*m
    omega
  visit := by
    intro b flag hb hn hu x
    obtain ⟨t,ht⟩ := first_exists hu
    obtain ⟨base,hbase⟩ := hn
    obtain ⟨w,hw⟩ := ho t x base
    obtain ⟨d,a,hfit,hfr⟩ := build_slice hm hb ht w
    have hf := d.v.scaled_favorable hfit.scaled
    refine ⟨d,hf,hfr,fun ω => ⟨a.pending hb ht hf ω,?_⟩⟩
    intro hp
    obtain ⟨k,z,hz,hk⟩ := witness a hfit ω hp
    have prior (θ) (hθ : θ ∈ worlds (d.next ω)) (u) (hlt : u < t) (i) :
        θ (i,u) = base (i,u) :=
      equal_known (Fintype.piFinset_subset _ _ (d.subset ω) hθ) hbase (ht.past u hlt i)
    obtain ⟨η,hη⟩ := d.nonempty ω ⟨base,hbase⟩
    refine ⟨O.reply η x,fun θ hθ => ?_⟩
    obtain ⟨hkθ,hθ'⟩ := hk θ hθ
    obtain ⟨hkη,hη'⟩ := hk η hη
    apply hw θ η (prior θ hθ) (prior η hη) k (hkθ.trans hkη.symm) (by rw [hkθ]; exact hz)
    intro j hj
    have hne : (d.next ω (j,t)).card ≠ 1 := fun h => hj (equal_known hθ hη h)
    rw [hkθ]
    exact ⟨hθ' j hne,hη' j hne⟩

end Feasibility.Disclosure.Simulation
