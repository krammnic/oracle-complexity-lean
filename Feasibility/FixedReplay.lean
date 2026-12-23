import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completion and replay for the fixed-map lower bound (Appendix E)

A table contains rejecting replies only. A deterministic machine may
branch on the whole preceding state. Off the table we complete the
function by the exact radial support of a single closed ball. The
existence of hard blocks and the survival of candidate centers are
explicit hypotheses, not conclusions of this file.
-/

noncomputable section
namespace Feasibility.FixedReplay
open scoped RealInnerProductSpace

variable {X S : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Oriented closed halfspace ⟨a,y⟩ ≤ b. -/
structure Cut (X : Type*) where
  a : X
  b : ℝ

abbrev Table (X : Type*) := X → Option (Cut X)

def Reject (c : Cut X) (w : X) := c.b < ⟪c.a, w⟫

def Covers (c : Cut X) (z : X) (ε : ℝ) :=
  ∀ y : X, ‖y - z‖ ≤ ε → ⟪c.a, y⟫ ≤ c.b

def Compatible (T : Table X) (P : Set X) (ε : ℝ) :=
  ∀ w c, T w = some c → Reject c w ∧ ∀ z ∈ P, Covers c z ε

def Extends (U T : Table X) := ∀ w c, T w = some c → U w = some c

/-- None is membership in a *completed* oracle. -/
def Valid (O : Table X) (z : X) (ε : ℝ) :=
  ∀ w, match O w with
    | none => ‖w-z‖ ≤ ε
    | some c => Reject c w ∧ Covers c z ε

def radial (z w : X) (ε : ℝ) : Cut X :=
  ⟨w-z, ⟪w-z,z⟫ + ‖w-z‖ * ε⟩

theorem covers_of_margin {c : Cut X} {z : X} {ε : ℝ}
    (h : ⟪c.a,z⟫ + ‖c.a‖ * ε ≤ c.b) : Covers c z ε := by
  intro y hy
  have H := (le_abs_self _).trans ((abs_real_inner_le_norm c.a (y-z)).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
  rw [inner_sub_right] at H
  linarith only [H,h]

theorem radial_valid {z w : X} {ε : ℝ} (hε : 0 ≤ ε) (hw : ε < ‖w-z‖) :
    Reject (radial z w ε) w ∧ Covers (radial z w ε) z ε := by
  refine ⟨?_, covers_of_margin le_rfl⟩
  have he := real_inner_self_eq_norm_sq (w-z)
  rw [inner_sub_right] at he
  change ⟪w-z,z⟫ + ‖w-z‖ * ε < ⟪w-z,w⟫
  linarith only [he, mul_lt_mul_of_pos_left hw (hε.trans_lt hw)]

def complete (T : Table X) (z : X) (ε : ℝ) : Table X :=
  fun w => match T w with
    | some c => some c
    | none => if ‖w-z‖ ≤ ε then none else some (radial z w ε)

theorem complete_extends (T : Table X) (z : X) (ε : ℝ) :
    Extends (complete T z ε) T := by
  intro w c h
  simp [complete,h]

theorem complete_valid {T : Table X} {P : Set X} {z : X} {ε : ℝ}
    (hε : 0 ≤ ε) (hT : Compatible T P ε) (hz : z ∈ P) :
    Valid (complete T z ε) z ε := by
  intro w
  unfold complete
  cases h : T w with
  | some c => exact ⟨(hT w c h).1, (hT w c h).2 z hz⟩
  | none =>
    by_cases hw : ‖w-z‖ ≤ ε
    · simpa only [if_pos hw] using hw
    · simpa only [if_neg hw] using radial_valid hε (lt_of_not_ge hw)

/-- A state may contain all addressing, advice, and previous replies.
Only the label of the next action matters for the replay argument. -/
inductive Action (X S : Type*) where
  | scalar (next : S)
  | ask (w : X) (next : Option (Cut X) → S)
  | output (y : X)
  | negative
  | invalid

def advance (step : S → Action X S) (O : Table X) (s : S) : S × ℕ × ℕ :=
  match step s with
    | .scalar t => (t,1,0)
    | .ask w k => (k (O w),0,1)
    | _ => (s,0,0)

/-- Deterministic execution with two separate counters. Terminal states
stay fixed with no further cost. -/
def run (step : S → Action X S) (O : Table X) (start : S) : ℕ → S × ℕ × ℕ
  | 0 => (start,0,0)
  | i+1 =>
    let p := run step O start i
    let a := advance step O p.1
    (a.1,p.2.1+a.2.1,p.2.2+a.2.2)

/-- All query steps use the table, so repeats use identical replies. -/
inductive Recorded (step : S → Action X S) (T : Table X) (start : S) : S → ℕ → ℕ → Prop
  | empty : Recorded step T start start 0 0
  | scalar {s t a b} : Recorded step T start s a b → step s = .scalar t →
      Recorded step T start t (a+1) b
  | ask {s w k a b c} : Recorded step T start s a b → step s = .ask w k → T w = some c →
      Recorded step T start (k (some c)) a (b+1)

variable {step : S → Action X S} {T U : Table X} {start s t : S} {a b e f : ℕ}

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem Recorded.extend (h : Recorded step T start t a b) (hu : Extends U T) :
    Recorded step U start t a b := by
  induction h with
  | empty => exact .empty
  | scalar _ hs ih => exact .scalar ih hs
  | ask _ hs hc ih => exact .ask ih hs (hu _ _ hc)

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem Recorded.append (h : Recorded step T start s a b) (h' : Recorded step T s t e f) :
    Recorded step T start t (a+e) (b+f) := by
  induction h' with
  | empty => exact h
  | scalar _ hs ih => exact .scalar ih hs
  | ask _ hs hc ih => exact .ask ih hs hc

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem Recorded.replay (h : Recorded step T start t a b) (hu : Extends U T) :
    run step U start (a+b) = (t,a,b) := by
  induction h with
  | empty => rfl
  | @scalar s t a b _ hs ih =>
    rw [show a+1+b = a+b+1 by omega, run, ih]
    simp [advance,hs]
  | ask _ hs hc ih =>
    rw [← Nat.add_assoc, run, ih]
    simp [advance,hs,hu _ _ hc]

def Failed (T : Table X) : Action X S → Prop
  | .output w => ∃ c, T w = some c
  | .negative | .invalid => True
  | _ => False

def Safe (z : X) (ε : ℝ) : Action X S → Prop
  | .output y => ‖y-z‖ ≤ ε
  | .negative | .invalid => False
  | _ => True

/-- Safety on allowed ball instances. Termination is not needed for a
lower bound on the cost of a forced prefix. -/
def Correct (step : S → Action X S) (start : S) (allowed : X → Prop) (ε : ℝ) :=
  ∀ z, allowed z → ∀ O, Valid O z ε → ∀ k, Safe z ε (step (run step O start k).1)

theorem no_failure {P : Set X} {ε : ℝ} {allowed : X → Prop}
    (hε : 0 ≤ ε) (hc : Correct step start allowed ε)
    (hp : ∃ z ∈ P, allowed z) (ht : Compatible T P ε)
    (h : Recorded step T start s a b) : ¬ Failed T (step s) := by
  obtain ⟨z,hz,ha⟩ := hp
  have H := hc z ha _ (complete_valid hε ht hz) (a+b)
  rw [h.replay (complete_extends T z ε)] at H
  change Safe z ε (step s) at H
  cases he : step s <;> rw [he] at H <;> simp only [Safe, Failed] at *
  · exact id
  · exact id
  · rintro ⟨c,he'⟩
    exact (not_lt_of_ge ((ht _ _ he').2 z hz _ H)) (ht _ _ he').1

/-- A cardinal bound on the support of the partial table. -/
def Small (T : Table X) (k : ℕ) :=
  ∃ L : Finset X, L.card ≤ k ∧ ∀ w c, T w = some c → w ∈ L

/-- The outstanding geometric premise. At block j, Live describes the
admissible surviving sets, including the volume invariant. The extra call
testing a terminal output may enter the table on the failure branch.
A nonterminal block must hit one of the two counters, and may add at most
q points to the support bound. -/
def HardBlocks (step : S → Action X S) (ε : ℝ) (J m q : ℕ)
    (Live : ℕ → Set X → Prop) : Prop :=
  ∀ j < J, ∀ P T, Live j P → Small T (j*q) → Compatible T P ε → ∀ s,
    ∃ (P' : Set X) (U : Table X) (t : S) (a b : ℕ),
      P' ⊆ P ∧ Live (j+1) P' ∧ Extends U T ∧ Compatible U P' ε ∧
      Recorded step U s t a b ∧ a ≤ m ∧ b ≤ q ∧
      (Failed U (step t) ∨ (a = m ∨ b = q) ∧ Small U ((j+1)*q))

/-- The budget is accumulated by induction from single-block events.
This theorem does not assume a lower bound on the total execution. -/
theorem accumulated {P₀ : Set X} {ε : ℝ} {allowed : X → Prop} {J m q n : ℕ}
    {Live : ℕ → Set X → Prop} (hε : 0 ≤ ε) (hc : Correct step start allowed ε)
    (hinit : Live 0 P₀) (hsurvive : ∀ j ≤ J, ∀ P, Live j P → ∃ z ∈ P, allowed z)
    (hblock : HardBlocks step ε J m q Live) (hq : m ≤ n*q) (j : ℕ) (hj : j ≤ J) :
    ∃ (P : Set X) (T : Table X) (t : S) (a b : ℕ),
      P ⊆ P₀ ∧ Live j P ∧ Small T (j*q) ∧ Compatible T P ε ∧
      Recorded step T start t a b ∧ j*m ≤ a+n*b := by
  induction j with
  | zero =>
    refine ⟨P₀, fun _ => none, start, 0, 0, Set.Subset.rfl, hinit,
      ⟨∅, by simp, fun w c h => by contradiction⟩, ?_, .empty, by simp⟩
    intro w c h
    contradiction
  | succ j ih =>
    obtain ⟨P,T,s,a,b,hP,hl,hsize,ht,hrec,hcost⟩ := ih (by omega)
    obtain ⟨P',U,t,e,f,hsub,hl',hex,hu,hnew,_,_,hend⟩ :=
      hblock j hj P T hl hsize ht s
    have H := (hrec.extend hex).append hnew
    have hn := no_failure hε hc (hsurvive (j+1) hj P' hl') hu H
    obtain ⟨hstop,hsize'⟩ := hend.resolve_left hn
    refine ⟨P',U,t,a+e,b+f,hsub.trans hP,hl',hsize',hu,H,?_⟩
    rw [Nat.succ_mul, Nat.mul_add]
    rcases hstop with he | hf
    · omega
    · rw [hf]
      omega

/-- After all J blocks choose just one center and complete just one
oracle. The deterministic execution on that oracle reproduces both
counters and the entire recorded sequence of rejecting replies. -/
theorem one_fixed_map {P₀ : Set X} {ε : ℝ} {allowed : X → Prop} {J m q n : ℕ}
    {Live : ℕ → Set X → Prop} (hε : 0 ≤ ε) (hc : Correct step start allowed ε)
    (hinit : Live 0 P₀) (hsurvive : ∀ j ≤ J, ∀ P, Live j P → ∃ z ∈ P, allowed z)
    (hblock : HardBlocks step ε J m q Live) (hq : m ≤ n*q) :
    ∃ (z : X) (O : Table X) (t : S) (a b : ℕ),
      z ∈ P₀ ∧ allowed z ∧ Valid O z ε ∧ Recorded step O start t a b ∧
      run step O start (a+b) = (t,a,b) ∧ J*m ≤ a+n*b := by
  obtain ⟨P,T,t,a,b,hP,hl,_,ht,hrec,hcost⟩ :=
    accumulated hε hc hinit hsurvive hblock hq J le_rfl
  obtain ⟨z,hz,ha⟩ := hsurvive J le_rfl P hl
  have he := complete_extends T z ε
  exact ⟨z,complete T z ε,t,a,b,hP hz,ha,complete_valid hε ht hz,
    hrec.extend he,hrec.replay he,hcost⟩

def charge (n : ℕ) (p : S × ℕ × ℕ) := p.2.1 + n*p.2.2

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem charge_mono (n : ℕ) (step : S → Action X S) (O : Table X) (start : S) :
    Monotone (fun k => charge n (run step O start k)) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [run,charge,Nat.mul_add]
  omega

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
/-- A terminal time may be given without saying how many actions occur
in the rejecting history. The charge at that terminal time still dominates
the charge of every prefix. -/
theorem output_cost {O : Table X} {k : ℕ} {w : X}
    (hout : step (run step O start k).1 = .output w) (n i : ℕ) :
    charge n (run step O start i) ≤ charge n (run step O start k) := by
  rcases le_total i k with h | h
  · exact charge_mono n step O start h
  · have he : run step O start i = run step O start k := by
      induction i, h using Nat.le_induction with
      | base => rfl
      | succ j _ ih =>
        rw [run, ih]
        simp [advance,hout]
    exact (congrArg (charge n) he).le

theorem terminating_cost {P₀ : Set X} {ε : ℝ} {allowed : X → Prop} {J m q n : ℕ}
    {Live : ℕ → Set X → Prop} (hε : 0 ≤ ε) (hc : Correct step start allowed ε)
    (hinit : Live 0 P₀) (hsurvive : ∀ j ≤ J, ∀ P, Live j P → ∃ z ∈ P, allowed z)
    (hblock : HardBlocks step ε J m q Live) (hq : m ≤ n*q)
    (hterm : ∀ z, allowed z → ∀ O, Valid O z ε →
      ∃ (k : ℕ) (w : X), step (run step O start k).1 = .output w) :
    ∃ (z : X) (O : Table X) (k : ℕ) (w : X),
      z ∈ P₀ ∧ allowed z ∧ Valid O z ε ∧ step (run step O start k).1 = .output w ∧
      ‖w-z‖ ≤ ε ∧ J*m ≤ charge n (run step O start k) := by
  obtain ⟨z,O,t,a,b,hz,ha,hvalid,_,he,hcost⟩ :=
    one_fixed_map hε hc hinit hsurvive hblock hq
  obtain ⟨k,w,hw⟩ := hterm z ha O hvalid
  have H := hc z ha O hvalid k
  rw [hw] at H
  refine ⟨z,O,k,w,hz,ha,hvalid,hw,H,?_⟩
  have hp := output_cost hw n (a+b)
  rw [he] at hp
  exact hcost.trans hp

/-- Restricting the survivors preserves every recorded strict rejection. -/
theorem restrict {P R : Set X} {ε : ℝ} (h : Compatible T P ε) (hr : R ⊆ P) :
    Compatible T R ε := fun w c hw => ⟨(h w c hw).1, fun z hz => (h w c hw).2 z (hr hz)⟩

theorem insert_fresh {P : Set X} {ε : ℝ} {w : X} {c : Cut X}
    (h : Compatible T P ε) (hfresh : T w = none)
    (hr : Reject c w) (hc : ∀ z ∈ P, Covers c z ε) :
    ∃ U, Extends U T ∧ Compatible U P ε ∧ U w = some c := by
  classical
  refine ⟨fun y => if y = w then some c else T y, ?_, ?_, by simp⟩
  · intro y b hb
    by_cases he : y = w
    · rw [he,hfresh] at hb
      contradiction
    · exact (if_neg he).trans hb
  · intro y b hb
    by_cases he : y = w
    · subst y
      simp only [if_true, Option.some.injEq] at hb
      subst b
      exact ⟨hr,hc⟩
    · exact h y b ((if_neg he).symm.trans hb)

section Trial

abbrev Pair (X : Type*) := WithLp 2 (X × X)

def pair (x y : X) : Pair X := (WithLp.equiv 2 _).symm (x,y)

def graph (M : X → X) (z : X) : Pair X := pair z (M z)

def perturbed (N : X → X) (b e Δ : X) : Pair X := pair (-N b + e + Δ) b

/-- N plays the role of the transpose of M. -/
def Transposed (M N : X → X) : Prop := ∀ b z, ⟪N b,z⟫ = ⟪b,M z⟫

theorem on_graph {M N : X → X} (hm : Transposed M N) (b e Δ z : X) :
    ⟪perturbed N b e Δ, graph M z⟫ = ⟪e,z⟫ + ⟪Δ,z⟫ := by
  change ⟪-N b + e + Δ,z⟫ + ⟪b,M z⟫ = _
  rw [inner_add_left, inner_add_left, inner_neg_left, hm b z]
  ring

theorem on_difference {M N : X → X} (hm : Transposed M N) (b e Δ z c : X) :
    ⟪perturbed N b e Δ, graph M z - graph M c⟫ = ⟪e,z-c⟫ + ⟪Δ,z-c⟫ := by
  rw [inner_sub_right, on_graph hm, on_graph hm, inner_sub_right, inner_sub_right]
  ring

omit [InnerProductSpace ℝ X] in
theorem pair_norm (x y : X) : ‖pair x y‖ ≤ ‖x‖ + ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖^2 + ‖y‖^2 ≤ _
  nlinarith only [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

omit [InnerProductSpace ℝ X] in
theorem normal_norm {N : X → X} {b e Δ : X} {L : ℝ} (hb : ‖b‖ ≤ L)
    (hN : ‖N b‖ ≤ L) (hsmall : ‖e‖ + ‖Δ‖ ≤ L) :
    ‖perturbed N b e Δ‖ ≤ 3 * L := by
  refine (pair_norm _ _).trans ?_
  have h := norm_add_le (-N b) e
  rw [norm_neg] at h
  linarith only [hb,hN,hsmall,h,norm_add_le (-N b + e) Δ]

/-- F(y) ≥ 2τ represented in the common orientation. -/
def mainCut (a o : Pair X) (τ : ℝ) : Cut (Pair X) :=
  ⟨-a, -(⟪a,o⟫ + 2*τ)⟩

theorem main_reject {a o w : Pair X} {τ : ℝ} (h : ⟪a,w-o⟫ < 2*τ) :
    Reject (mainCut a o τ) w := by
  change -(⟪a,o⟫ + 2*τ) < ⟪-a,w⟫
  rw [inner_neg_left]
  rw [inner_sub_right] at h
  linarith only [h]

/-- The main cut contains every ball on the retained side of the
perturbation, for L = √d and ε small at the scale τ. -/
theorem main_covers {M N : X → X} (hm : Transposed M N) {b e Δ z c : X}
    {L ε τ : ℝ} (hb : ‖b‖ ≤ L) (hN : ‖N b‖ ≤ L) (hsmall : ‖e‖ + ‖Δ‖ ≤ L)
    (hε : 0 ≤ ε) (hscale : 3*L*ε < τ)
    (herr : ‖e‖ * ‖z-c‖ ≤ τ/100) (hkeep : 4*τ ≤ ⟪Δ,z-c⟫) :
    Covers (mainCut (perturbed N b e Δ) (graph M c) τ) (graph M z) ε := by
  let a := perturbed N b e Δ
  have hn := mul_le_mul_of_nonneg_right (normal_norm hb hN hsmall) hε
  have he := (neg_le_abs _).trans ((abs_real_inner_le_norm e (z-c)).trans herr)
  have heq := on_difference hm b e Δ z c
  rw [inner_sub_right] at heq
  have hτ : 0 < τ := lt_of_le_of_lt (by have := (norm_nonneg _).trans hb; positivity) hscale
  apply covers_of_margin
  change ⟪-a, graph M z⟫ + ‖-a‖ * ε ≤ -(⟪a, graph M c⟫ + 2*τ)
  rw [inner_neg_left,norm_neg]
  unfold a
  linarith only [hn,he,heq,hτ,hscale,hkeep]

/-- A signed coordinate cut rejects beyond one and contains all candidate
balls when its normal has norm at most one. -/
theorem coordinate_cut {u z : X} {w : Pair X} {M : X → X} {ε : ℝ}
    (hu : ‖u‖ ≤ 1) (hz : ⟪u,z⟫ ≤ 1/4) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/4)
    (hw : 1 < ⟪pair u 0,w⟫) :
    Reject (⟨pair u 0,1/2⟩ : Cut (Pair X)) w ∧
      Covers (⟨pair u 0,1/2⟩ : Cut (Pair X)) (graph M z) ε := by
  refine ⟨(by change 1/2 < _; linarith only [hw]), covers_of_margin ?_⟩
  have hn := pair_norm u (0 : X)
  rw [norm_zero,add_zero] at hn
  change ⟪u,z⟫ + ⟪(0:X),M z⟫ + ‖pair u 0‖ * ε ≤ 1/2
  rw [inner_zero_left]
  linarith only [hz,hsmall,mul_le_mul_of_nonneg_right (hn.trans hu) hε]

/-- Graph rows vanish at every center, so the signed row cut needs only
the two-norm bound on its normal. -/
theorem row_cut {M N : X → X} (hm : Transposed M N) {u z : X} {w : Pair X} {ε b : ℝ}
    (hu : ‖u‖ ≤ 1) (hN : ‖N u‖ ≤ 1) (hε : 0 ≤ ε) (hscale : 2*ε < b)
    (hw : 2*b < ⟪pair (-N u) u,w⟫) :
    Reject (⟨pair (-N u) u,b⟩ : Cut (Pair X)) w ∧
      Covers (⟨pair (-N u) u,b⟩ : Cut (Pair X)) (graph M z) ε := by
  refine ⟨(by change b < _; linarith only [hw,hscale,hε]), covers_of_margin ?_⟩
  have hn := pair_norm (-N u) u
  rw [norm_neg] at hn
  have hn' : ‖pair (-N u) u‖ ≤ 2 := by linarith only [hn,hN,hu]
  change ⟪-N u,z⟫ + ⟪u,M z⟫ + ‖pair (-N u) u‖ * ε ≤ b
  rw [inner_neg_left, hm u z]
  linarith only [hscale,mul_le_mul_of_nonneg_right hn' hε]

end Trial

end Feasibility.FixedReplay
