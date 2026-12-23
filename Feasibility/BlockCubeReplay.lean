import Feasibility.BlockCubeResponse

/-!
# Actual runs from fixed trial normals

A trial is indexed by a pair of normal blocks (A,b). There is a stopped
replay at every sufficiently small perturbation of A = -T b. If the
one-cut claim fails, no other replay can have its first normal block
at an intermediate distance in the free plane.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Real FixedReplay BlockWitness MeasureTheory
open scoped RealInnerProductSpace

variable {d n m q : ℕ} {T : Mat d} {ℓ : ℝ} {S : Type*} {h : 2*d ≤ n}
  {step : S → Action (Vec n) S} {R : Request d (Vec n) S} {b A : Vec d}

def menu (h : 2*d ≤ n) (T : Mat d) (ℓ : ℝ) (b A : Vec d) (c : Space d) (j : Tag d) :=
  response h T ℓ b (A + T b) 0 c j

theorem menu_eq (h : 2*d ≤ n) (T : Mat d) (ℓ : ℝ) (b A Δ : Vec d) (c : Space d)
    (j : Tag d) :
    menu h T ℓ b (A + Δ) c j = response h T ℓ b (A + T b) Δ c j := by
  rcases j with _ | ⟨(_|_),i,s⟩
  · have e : perturbed T b (A + Δ + T b) 0 = perturbed T b (A + T b) Δ := by
      unfold perturbed
      congr 1
      abel
    simp only [menu,response,cut,e]
  · rfl
  · rfl

def Replay (step : S → Action (Vec n) S) (h : 2*d ≤ n) (T : Mat d)
    (ℓ : ℝ) (q : ℕ) (R : Request d (Vec n) S) (b A : Vec d) : Prop :=
  ∃ (U : Table (Vec n)) (t : S) (a f : ℕ), Extends U R.table ∧
    (∀ w c, U w = some c → R.table w = some c ∨
      (Reject c w ∧ ∃ j, c = menu h T ℓ b A (centroid R.body) j)) ∧
    Recorded step U R.state t a f ∧ a ≤ d*q ∧ f ≤ q ∧
    (Failed U (step t) ∨ a = d*q ∨ f = q)

theorem exhausted {X : Type*} (step : S → Action X S) (U : Table X)
    (hu : ∀ w, ∃ c, U w = some c) (s : S) (m q : ℕ) :
    ∃ t a f, Recorded step U s t a f ∧ a ≤ m ∧ f ≤ q ∧
      (Failed U (step t) ∨ a = m ∨ f = q) := by
  by_contra hn
  have go (i : ℕ) : ∃ t a f, Recorded step U s t a f ∧ a ≤ m ∧ f ≤ q ∧ a+f=i := by
    induction i with
    | zero => exact ⟨s,0,0,.empty,Nat.zero_le _,Nat.zero_le _,rfl⟩
    | succ i ih =>
      obtain ⟨t,a,f,hr,ha,hf,hi⟩ := ih
      have stop : ¬ (Failed U (step t) ∨ a = m ∨ f = q) :=
        fun H => hn ⟨t,a,f,hr,ha,hf,H⟩
      push_neg at stop
      cases hst : step t with
      | scalar u => exact ⟨u,a+1,f,.scalar hr hst,by omega,hf,by omega⟩
      | ask w k =>
        obtain ⟨c,hc⟩ := hu w
        exact ⟨k (some c),a,f+1,.ask hr hst hc,ha,by omega,by omega⟩
      | output y => exact (stop.1 (hst.symm ▸ (show Failed U (.output y : Action X S) from hu y))).elim
      | negative => exact (stop.1 (by rw [hst]; trivial)).elim
      | invalid => exact (stop.1 (by rw [hst]; trivial)).elim
  obtain ⟨t,a,f,_,ha,hf,hi⟩ := go (m+q+1)
  omega

theorem run_near (step : S → Action (Vec n) S) (h : 2*d ≤ n)
    (q : ℕ) (hd : 0 < d) (hc : centroid R.body ∈ cube d)
    (hb : bounded b) (he : ‖A + T b‖ ≤ tau ℓ/(100*d)) :
    Replay step h T ℓ q R b A := by
  choose J hj using rejects h T hd hc hb he
  let U : Table (Vec n) := fun w => match R.table w with
    | some c => some c
    | none => some (menu h T ℓ b A (centroid R.body) (J w))
  have hu (w) : ∃ c, U w = some c := by
    unfold U
    cases R.table w <;> exact ⟨_,rfl⟩
  obtain ⟨t,a,f,hr⟩ := exhausted step U hu R.state (d*q) q
  refine ⟨U,t,a,f,?_,?_,hr⟩
  · intro w c hw
    simp [U,hw]
  · intro w c hw
    cases hw' : R.table w with
    | none =>
      simp only [U,hw',Option.some.injEq] at hw
      subst c
      exact .inr ⟨hj w,J w,rfl⟩
    | some u =>
      left
      simpa only [U,hw'] using hw

theorem successful (H : Scale d ℓ) (ht : SmallMatrix T) (hb : bounded b)
    (he : ‖A + T b‖ ≤ tau ℓ/(100*d))
    {v : Space d} (hp : InPlane v R.plane)
    (hlo : delta ℓ/2 ≤ ‖vec v‖) (hhi : ‖vec v‖ ≤ delta ℓ)
    (hr : Replay step h T ℓ q R b (A + vec v)) :
    OneCut step (padded n T) centroid (exp (-ℓ)) ℓ m q R := by
  intro hs hk hv hm _ _ hc
  obtain ⟨U,t,a,f,hu,hy,hts⟩ := hr
  refine ⟨v,U,t,a,f,hp,?_,hu,?_,hts⟩
  · have hl := pow_le_pow_left₀ (half_pos (delta_pos ℓ)).le hlo 2
    simpa only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,vec] using hl
  intro w c hw
  rcases hy w c hw with hy' | ⟨hr',j,rfl⟩
  · exact FixedReplay.restrict hc (Set.image_mono Set.inter_subset_left) w c hy'
  · refine ⟨hr',?_⟩
    rw [menu_eq]
    exact retained_balls h H ht hs (centroid_mem hs hk hv hm) hb he hhi j

theorem no_annulus (H : Scale d ℓ) (ht : SmallMatrix T) (hb : bounded b)
    (he : ‖A + T b‖ ≤ tau ℓ/(100*d))
    (hn : ¬ OneCut step (padded n T) centroid (exp (-ℓ)) ℓ m q R)
    {A' : Vec d} (hp : InPlane (fun i => (A' - A) i) R.plane)
    (hr : Replay step h T ℓ q R b A') :
    ¬ (delta ℓ/2 < ‖A' - A‖ ∧ ‖A' - A‖ < delta ℓ) := by
  rintro ⟨hl,hu⟩
  apply hn
  apply successful (h := h) H ht hb he hp hl.le hu.le
  change Replay step h T ℓ q R b (A + (A' - A))
  rwa [add_sub_cancel]

theorem sample_bounded (w : Cube.NoisyDraw d) : bounded (Cube.noisyVector w) :=
  fun _ => Cube.cap_le zero_le_one _

end Feasibility.Survivors.Trial
