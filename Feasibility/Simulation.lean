import Feasibility.Uniform

/-!
# Adaptive simulation by posterior resampling

A world fixes one sign-offset pair at every coordinate and every level.
A slice selects a nonempty collection of currently hidden coordinates,
with the exact remaining supports, and performs the one-visit experiment.
We prove the conditional law, then construct a finite accounting tree for
arbitrary deterministic policies whose oracle satisfies a local screening
condition. Branches may revisit partial levels. No bound on the number of
visits, on the number of calls, or on information gained is a premise.
-/
noncomputable section
namespace Feasibility.Disclosure.Simulation

open Finset
open scoped Classical

abbrev Key (m S : ℕ) := Fin m × Fin S
abbrev Pair (m : ℕ) := Bool × Fin (64 * m)
abbrev World (m S : ℕ) := Key m S → Pair m
abbrev Box (m S : ℕ) := Key m S → Finset (Pair m)

variable {m S : ℕ}

def worlds (B : Box m S) : Finset (World m S) := Fintype.piFinset B

def mean (B : Box m S) (f : World m S → ℝ) : ℝ :=
  (∑ θ ∈ worlds B, f θ) / (worlds B).card

def sizes (B : Box m S) : Tree.Sizes m S := fun j => (B j).card

def mass (B : Box m S) : ℕ := ∑ j, (B j).card

def initial (m S : ℕ) : Box m S := fun _ => univ

theorem initial_sizes : sizes (initial m S) = fun _ => 128 * m := by
  funext j
  simp [sizes, initial, Pair]
  omega

/-- A visit on a selection of coordinates. The enumeration of their old
supports can be chosen anew at every visit. -/
structure Slice (B : Box m S) where
  v : Visit
  dim : v.m = m
  active : 0 < v.n
  e : v.I ↪ Key m S
  encode : ∀ i, v.A i ↪ Pair m
  cover : ∀ i, B (e i) = univ.map (encode i)

namespace Slice
variable {B : Box m S} (d : Slice B)

/-- Replace precisely the selected supports by the one-visit posterior. -/
def next (ω : d.v.World) : Box m S :=
  Function.extend d.e (fun i => (d.v.after ω i).map (d.encode i)) B

@[simp] theorem next_key (ω : d.v.World) (i : d.v.I) :
    d.next ω (d.e i) = (d.v.after ω i).map (d.encode i) :=
  d.e.injective.extend_apply _ _ _

theorem next_fixed (ω : d.v.World) {j : Key m S} (hj : ∀ i, d.e i ≠ j) :
    d.next ω j = B j :=
  Function.extend_apply' _ _ _ (not_exists.mpr hj)

theorem update (ω : d.v.World) :
    Tree.Update d.v ω d.e (sizes B) (sizes (d.next ω)) := by
  refine ⟨d.dim, fun i => ?_, fun i => ?_, fun j hj => ?_⟩
  · simp [sizes, d.cover, Visit.A]
  · simp [sizes]
  · rw [sizes, sizes, d.next_fixed ω hj]

theorem subset (ω : d.v.World) (j : Key m S) : d.next ω j ⊆ B j := by
  by_cases h : ∃ i, d.e i = j
  · obtain ⟨i,rfl⟩ := h
    rw [d.next_key, d.cover]
    exact map_subset_map.mpr (subset_univ _)
  · rw [d.next_fixed ω (not_exists.mp h)]

theorem smaller (ω : d.v.World) : mass (d.next ω) < mass B := by
  apply sum_lt_sum (fun j _ => card_le_card (d.subset ω j))
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => d.v.score j (ω j))
    (show (univ : Finset d.v.I).Nonempty from
      ⟨⟨0,d.active⟩,mem_univ _⟩)
  have hh : d.v.seen ω i :=
    Or.inl (fun j _ => (hi j (mem_univ j)).trans (le_add_of_nonneg_right d.v.wlo))
  refine ⟨d.e i, mem_univ _, ?_⟩
  rw [d.next_key, d.cover, card_map, card_map, Visit.after, if_pos hh,
    card_singleton, card_univ, Fintype.card_fin]
  have := d.v.pos
  have := d.v.large i
  omega

theorem nonempty (ω : d.v.World) (h : (worlds B).Nonempty) :
    (worlds (d.next ω)).Nonempty := by
  apply Fintype.piFinset_nonempty.mpr
  intro j
  by_cases hj : ∃ i, d.e i = j
  · obtain ⟨i,rfl⟩ := hj
    rw [d.next_key]
    have hr : d.v.sameFull ω ω :=
      ⟨fun _ => ⟨Iff.rfl,fun _ => rfl⟩, fun _ _ => rfl⟩
    have hh : ω ∈ Fintype.piFinset (d.v.after ω) := by
      rw [← d.v.full_rectangular]
      exact mem_filter.mpr ⟨mem_univ _,hr⟩
    exact ⟨_,mem_map.mpr ⟨ω i,Fintype.mem_piFinset.mp hh i,rfl⟩⟩
  · rw [d.next_fixed ω (not_exists.mp hj)]
    exact Fintype.piFinset_nonempty.mp h j

/-- Restrict a global input to the chosen coordinates in their current
enumeration. This uses precisely the coverage of the old supports. -/
theorem restrict {θ : World m S} (hθ : θ ∈ worlds B) :
    ∃ τ : d.v.World, ∀ i, d.encode i (τ i) = θ (d.e i) := by
  have aux (i : d.v.I) : ∃ a : d.v.A i, d.encode i a = θ (d.e i) := by
    have hi := Fintype.mem_piFinset.mp hθ (d.e i)
    rw [d.cover] at hi
    obtain ⟨a,_,ha⟩ := mem_map.mp hi
    exact ⟨a,ha⟩
  exact Classical.skolem.mp aux

theorem fiber {θ : World m S} (hθ : θ ∈ worlds B)
    {τ : d.v.World} (ht : ∀ i, d.encode i (τ i) = θ (d.e i)) (ω : d.v.World) :
    θ ∈ worlds (d.next ω) ↔ d.v.sameFull τ ω := by
  have hm : θ ∈ worlds (d.next ω) ↔ d.v.sameFull ω τ := by
    have hr : d.v.sameFull ω τ ↔ ∀ i, τ i ∈ d.v.after ω i := by
      simpa only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset] using
        (show τ ∈ univ.filter (d.v.sameFull ω) ↔ τ ∈ Fintype.piFinset (d.v.after ω) by
          rw [d.v.full_rectangular])
    rw [hr,worlds,Fintype.mem_piFinset]
    constructor
    · intro h i
      specialize h (d.e i)
      rw [d.next_key, ← ht] at h
      exact (mem_map' _).mp h
    · intro h j
      by_cases hj : ∃ i, d.e i = j
      · obtain ⟨i,rfl⟩ := hj
        rw [d.next_key, ← ht]
        exact (mem_map' _).mpr (h i)
      · rw [d.next_fixed ω (not_exists.mp hj)]
        exact Fintype.mem_piFinset.mp hθ j
  have sym {a b : d.v.World} (h : d.v.sameFull a b) : d.v.sameFull b a :=
    ⟨d.v.same_symm h.1,fun i hi => (h.2 i ((d.v.seen_same h.1 i).mpr hi)).symm⟩
  exact hm.trans ⟨sym,sym⟩

/-- Untouched supports cancel between the old and new counts. -/
theorem card_identity (τ : d.v.World) :
    (worlds (d.next τ)).card * Fintype.card d.v.World =
      (univ.filter (d.v.sameFull τ)).card * (worlds B).card := by
  let U := univ.image d.e
  have split (b : Box m S) :
      (worlds b).card = (∏ i, (b (d.e i)).card) * ∏ j ∈ Uᶜ, (b j).card := by
    rw [worlds,Fintype.card_piFinset,← prod_mul_prod_compl U]
    rw [show (∏ j ∈ U, (b j).card) = ∏ i, (b (d.e i)).card from
      prod_image d.e.injective.injOn]
  have hc : (∏ j ∈ Uᶜ, (d.next τ j).card) = ∏ j ∈ Uᶜ, (B j).card := by
    apply prod_congr rfl
    intro j hj
    rw [d.next_fixed τ (by simpa [U] using hj)]
  rw [split,split,hc,d.v.full_card]
  simp only [d.next_key, d.cover, card_map, card_univ, Visit.World, Visit.A, Fintype.card_pi]
  ring

/-- A fixed full input has exactly its uniform prior weight when one
first samples a visit and then resamples uniformly on its full record. -/
theorem weight {θ : World m S} (hθ : θ ∈ worlds B) (a : ℝ) :
    (∑ ω : d.v.World, if θ ∈ worlds (d.next ω) then a / (worlds (d.next ω)).card
        else 0) = a / (worlds B).card * Fintype.card d.v.World := by
  obtain ⟨τ,ht⟩ := d.restrict hθ
  rw [← sum_filter]
  have hs : univ.filter (fun ω => θ ∈ worlds (d.next ω)) =
      univ.filter (d.v.sameFull τ) := by
    ext ω
    simp only [mem_filter,d.fiber hθ ht]
  rw [hs]
  calc
    _ = ∑ _ω ∈ univ.filter (d.v.sameFull τ), a / (worlds (d.next τ)).card := by
      apply sum_congr rfl
      intro ω hω
      have he := d.v.after_same (mem_filter.mp hω).2
      simp only [next, he]
    _ = _ := by
      have hb : (0:ℝ) < (worlds B).card := by
        exact_mod_cast card_pos.mpr (show (worlds B).Nonempty from ⟨θ,hθ⟩)
      have hd : (0:ℝ) < (worlds (d.next τ)).card := by
        exact_mod_cast card_pos.mpr (d.nonempty τ ⟨θ,hθ⟩)
      have hc : ((worlds (d.next τ)).card : ℝ) * Fintype.card d.v.World =
          (univ.filter (d.v.sameFull τ)).card * ((worlds B).card : ℝ) := by
        exact_mod_cast d.card_identity τ
      rw [sum_const,nsmul_eq_mul]
      simp only [Visit.World, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod] at hc
      field_simp
      linarith only [congrArg (fun x : ℝ => a * x) hc]

theorem tower (f : World m S → ℝ) :
    d.v.mean (fun ω => mean (d.next ω) f) = mean B f := by
  have hs (ω : d.v.World) : mean (d.next ω) f =
      ∑ θ ∈ worlds B, if θ ∈ worlds (d.next ω) then f θ / (worlds (d.next ω)).card
        else 0 := by
    rw [mean, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (show worlds (d.next ω) ⊆ worlds B from Fintype.piFinset_subset _ _ (d.subset ω)),sum_div]
  rw [Visit.mean, div_eq_iff d.v.worlds_pos.ne']
  simp_rw [hs]
  rw [sum_comm,mean,sum_div,sum_mul]
  exact sum_congr rfl (fun θ hθ => d.weight hθ _)

end Slice

variable {X Y H : Type*}

/-- Responses are fixed by the input and the query. A candidate output
uses the same point space, but need not have been queried. -/
structure Oracle (m S : ℕ) (X Y : Type*) where
  reply : World m S → X → Y
  good : World m S → X → Prop

/-- A deterministic policy can store arbitrary history in its state. -/
structure Policy (X Y H : Type*) where
  point : H → X
  finish : H → Bool
  step : H → Y → H

/-- Exact execution semantics. A final output costs zero actual oracle
calls. The extra call is paid only by the accounting tree. -/
inductive Outcome (O : Oracle m S X Y) (P : Policy X Y H) (θ : World m S) :
    H → ℝ → ℝ → Prop where
  | output {h} (he : P.finish h = true) :
      Outcome O P θ h (Visit.bit (O.good θ (P.point h))) 0
  | query {h a c} (he : P.finish h = false)
      (next : Outcome O P θ (P.step h (O.reply θ (P.point h))) a c) :
      Outcome O P θ h a (c + 1)

variable {O : Oracle m S X Y} {P : Policy X Y H}

theorem Outcome.bounds {θ : World m S} {h : H} {a c : ℝ} (t : Outcome O P θ h a c) :
    a ≤ 1 ∧ 0 ≤ c := by
  induction t with
  | output => exact ⟨by unfold Visit.bit; split <;> norm_num, le_rfl⟩
  | query _ _ ih => exact ⟨ih.1,add_nonneg ih.2 zero_le_one⟩

/-- The remaining obligation for an oracle family is local. For one
query on an unfinished reachable box, find a slice. A pass allows the
same point to continue on a fresh level. On a stop the reply must be
constant on the message fiber and the point must fail the accuracy test.
The invariant may refer to a box and a free continuation flag only. -/
structure Screening (O : Oracle m S X Y) where
  invariant : Box m S → Bool → Prop
  start : invariant (initial m S) false
  visit : ∀ B free, invariant B free → (worlds B).Nonempty →
    ¬ (∀ j, sizes B j = 1) → ∀ x : X,
    ∃ d : Slice B, d.v.favorable ∧ (free = true → d.v.fresh) ∧
      ∀ ω : d.v.World,
        invariant (d.next ω) (decide (d.v.passes ω)) ∧
        (¬ d.v.passes ω → ∃ y : Y, ∀ θ ∈ worlds (d.next ω),
          O.reply θ x = y ∧ ¬ O.good θ x)

theorem mean_nonneg {B : Box m S} {f : World m S → ℝ}
    (h : ∀ θ ∈ worlds B, 0 ≤ f θ) : 0 ≤ mean B f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem mean_const {B : Box m S} (hB : (worlds B).Nonempty) (a : ℝ) :
    mean B (fun _ => a) = a := by
  have hc : (0:ℝ) < (worlds B).card := by exact_mod_cast card_pos.mpr hB
  rw [mean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hc.ne']

theorem mean_le {B : Box m S} (hB : (worlds B).Nonempty) {f : World m S → ℝ} {a : ℝ}
    (h : ∀ θ ∈ worlds B, f θ ≤ a) : mean B f ≤ a := by
  rw [← mean_const hB a]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem mean_sub_one {B : Box m S} (hB : (worlds B).Nonempty) (f : World m S → ℝ) :
    mean B (fun θ => f θ - 1) + 1 = mean B f := by
  have hc := mean_const hB 1
  unfold mean at *
  rw [sum_sub_distrib,sub_div,hc,sub_add_cancel]

/-- Every unfinished branch strictly reduces the sum of support sizes.
The construction therefore needs no uniform bound on the adaptive policy's
depth. When all supports are singletons we can stop, even if the solver
would use additional queries. -/
theorem simulate (s : Screening O) (P : Policy X Y H)
    (B : Box m S) (free : Bool) (hB : (worlds B).Nonempty)
    (hi : s.invariant B free) (h : H) (A C : World m S → ℝ)
    (hr : ∀ θ ∈ worlds B, Outcome O P θ h (A θ) (C θ)) :
    ∃ t : Tree, t.Run free (sizes B) ∧ mean B A ≤ t.success ∧
      t.calls free ≤ mean B C + (if free then 0 else 1) := by
  induction B using (measure mass).wf.induction generalizing h free A C with
  | h B ih =>
    by_cases hdone : ∀ j, sizes B j = 1
    · refine ⟨.stop true,?_,?_,?_⟩
      · rw [Tree.Run]
        exact fun _ => hdone
      · simpa only [Tree.success,↓reduceIte] using
          (mean_le hB (fun θ hθ => (hr θ hθ).bounds.1))
      · rw [Tree.calls]
        exact add_nonneg (mean_nonneg (fun θ hθ => (hr θ hθ).bounds.2))
          (by split <;> norm_num)
    obtain ⟨d,hfav,hfresh,hnext⟩ := s.visit B free hi hB hdone (P.point h)
    have children (ω : d.v.World) :
        ∃ t : Tree, t.Run (decide (d.v.passes ω)) (sizes (d.next ω)) ∧
          mean (d.next ω) A ≤ t.success ∧
          t.calls (decide (d.v.passes ω)) ≤ mean (d.next ω) C := by
      have hn := d.nonempty ω hB
      have hx := Fintype.piFinset_subset _ _ (d.subset ω)
      have hr' (θ) (hθ : θ ∈ worlds (d.next ω)) := hr θ (hx hθ)
      have recstep := ih (d.next ω) (d.smaller ω) _ hn (hnext ω).1
      by_cases hp : d.v.passes ω
      · obtain ⟨t,ht,ha,hc⟩ := recstep h A C hr'
        exact ⟨t,ht,ha,by simpa [hp] using hc⟩
      obtain ⟨y,hy⟩ := (hnext ω).2 hp
      cases he : P.finish h with
      | true =>
        refine ⟨.stop false,?_,?_,?_⟩
        · simp [Tree.Run]
        · simp only [Tree.success,Bool.false_eq_true,↓reduceIte]
          apply mean_le hn
          intro θ hθ
          have hrθ := hr' θ hθ
          generalize ha : A θ = a at hrθ ⊢
          generalize hc : C θ = c at hrθ
          cases hrθ with
          | output => simp [Visit.bit,(hy θ hθ).2]
          | query hq => simp [he] at hq
        · rw [Tree.calls]
          exact mean_nonneg (fun θ hθ => (hr' θ hθ).bounds.2)
      | false =>
        have htail (θ) (hθ : θ ∈ worlds (d.next ω)) :
            Outcome O P θ (P.step h y) (A θ) (C θ - 1) := by
          have hrθ := hr' θ hθ
          generalize ha : A θ = a at hrθ ⊢
          generalize hc : C θ = c at hrθ ⊢
          cases hrθ with
          | output ho => simp [he] at ho
          | query _ next =>
            rw [add_sub_cancel_right,← (hy θ hθ).1]
            exact next
        obtain ⟨t,ht,ha,hc⟩ := recstep (P.step h y) A (fun θ => C θ - 1) htail
        refine ⟨t,ht,ha,?_⟩
        simpa [hp,mean_sub_one hn C] using hc
    choose next hrun hsucc hcost using children
    refine ⟨.visit d.v next,?_,?_,?_⟩
    · rw [Tree.Run]
      exact ⟨hfav,hfresh,d.e,fun ω => ⟨_,d.update ω,hrun ω⟩⟩
    · rw [Tree.success,← d.tower A]
      exact d.v.mean_mono hsucc
    · rw [Tree.calls,← d.tower C,add_comm]
      exact add_le_add_right (d.v.mean_mono hcost) _

/-- The root conditional tree required by the tape-averaging theorem. -/
theorem simulate_root (hm : 0 < m) (s : Screening O) (P : Policy X Y H) (h : H)
    (A C : World m S → ℝ) (hr : ∀ θ, Outcome O P θ h (A θ) (C θ)) :
    ∃ t : Tree, Tree.Run (m := m) (S := S) t false (fun _ => 128 * m) ∧
      (∑ θ, A θ) / (Fintype.card (World m S) : ℝ) ≤ t.success ∧
      t.calls false ≤ (∑ θ, C θ) / (Fintype.card (World m S) : ℝ) + 1 := by
  have hn : (worlds (initial m S)).Nonempty :=
    ⟨fun _ => (true,⟨0,by omega⟩),mem_univ _⟩
  have ht := simulate s P _ false hn s.start h A C (fun θ _ => hr θ)
  rw [initial_sizes] at ht
  simpa only [mean,worlds,initial,Fintype.piFinset_univ,card_univ,Bool.false_eq_true,
    ↓reduceIte] using ht

open MeasureTheory

/-- Randomized solvers may use any probability space for their external
tape. The only execution premise is almost-sure ordinary termination with
the specified success indicator and query cost on each input. -/
theorem experiment {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (hm : 0 < m) (s : Screening O) (P : Ω → Policy X Y H) (h : Ω → H)
    (A : World m S → Set Ω) (C : World m S → Ω → ℝ) (Q : ℝ)
    (ha : ∀ θ, MeasurableSet (A θ)) (hc : ∀ θ, Integrable (C θ) ν)
    (hs : ∀ θ, 2 / 3 ≤ ν.real (A θ)) (hq : ∀ θ, (∫ ω, C θ ω ∂ν) ≤ Q)
    (hr : ∀ θ, ∀ᵐ ω ∂ν, Outcome O (P ω) θ (h ω)
      ((A θ).indicator (1 : Ω → ℝ) ω) (C θ ω)) :
    Uniform.Experiment ν m S Q A C := by
  refine ⟨ha,hc,hs,hq,?_⟩
  filter_upwards [ae_all_iff.mpr hr] with ω hw
  exact simulate_root hm s (P ω) (h ω) _ _ hw

end Feasibility.Disclosure.Simulation
