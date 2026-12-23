import Feasibility.ControllerTrace
import Feasibility.ControllerRun

/-!
# The online controller using the scheduled model

At each request we extend only the observed prefix and use its current
snapshot. Later extensions preserve the entire record of models used.
-/
noncomputable section
namespace Feasibility.Edits.Controller
open Matrix Determinant Progress Endpoint Center Finset
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι]
    {l : d → ℝ} {U A : ℝ} {J n : ℕ} {B C : Board l A} {W W' : Tape d}

/-- Exact correspondence with the current rows and their inverse-squared
slack weights, in the row order used by the local recentering proof. -/
def Fits (I : Finset ℕ) (V : ℕ → d → ℝ) (u : ℕ → ℝ)
    (S : State d ι) (N : Matrix ι d ℝ) : Prop :=
  ∃ e : ι ≃ ↥I, (∀ i, N i = V (e i).val) ∧
    ∀ i, u (e i).val = -2 * Real.log (S.s i)

omit [DecidableEq d] [Fintype ι] in
theorem Fits.lift (h : W.Preserves W' n) {t : ℕ} (ht : t ≤ n)
    {S : State d ι} {N : Matrix ι d ℝ}
    (hf : Fits (W.H.active t) W.V (W.H.u t) S N) :
    Fits (W'.H.active t) W'.V (W'.H.u t) S N := by
  rw [h.sets _ ht, h.weights _ ht]
  obtain ⟨e, hN, hs⟩ := hf
  exact ⟨e, fun i => (hN i).trans (h.vectors _ ((W.born t _ (e i).property).trans_le ht)).symm, hs⟩

/-- Every recentering in the route uses exactly the scheduled model. -/
inductive Scheduled (U : ℝ) (J : ℕ) (B : Board l A) (W : Tape d) :
    ℕ → Board l A → Prop
  | initial : Scheduled U J B W 0 B
  | next {n : ℕ} {C : Board l A} {ι : Type} [Fintype ι] {S T : State d ι}
      {N : Matrix ι d ℝ} {p : ℕ} (prior : Scheduled U J B W n C)
      (e : Fin p ≃ ι) (change : Change C.N C.S.s N S.s)
      (ref : RefEdit (slackRows C.N C.S.r) (slackRows N S.r))
      (fit : Fits (W.H.active (n+1)) W.V (W.H.u (n+1)) S N)
      (result : Result S l N U A (W.model J (n+1) l S.z (capK A S.h)) T)
      (hc : (reState e T).Centered l (reRows e N) A)
      (space : (p : ℝ) * β ≤ Fintype.card d + β) :
      Scheduled U J B W (n+1) ⟨p, reState e T, reRows e N, hc, space⟩

theorem Scheduled.lift (hs : Scheduled U J B W n C) (h : W.Preserves W' n) :
    Scheduled U J B W' n C := by
  induction hs with
  | initial => exact .initial
  | @next n C ι _ S T N p prior e ch ref fit result hc space ih =>
    have h' : W.Preserves W' n := ⟨fun t ht => h.sets t (by omega),
      fun t ht => h.weights t (by omega), fun i hi => h.vectors i (by omega)⟩
    refine .next (ih h') e ch ref (fit.lift h le_rfl) ?_ hc space
    rw [h.model J _ le_rfl]
    exact result

/-- The difference between stored and recentered log weights is the only
drift that the next request has to pay for. -/
structure Memory (U : ℝ) (J : ℕ) (B : Board l A) (n : ℕ) (C : Board l A) where
  tape : Tape d
  key : Fin C.p → ℕ
  inj : Function.Injective key
  active : tape.H.active n = ids key
  normal : ∀ i, C.N i = tape.V (key i)
  movement : ∑ i, (-2 * Real.log (C.S.s i) - tape.H.u n (key i))^2 ≤ (1:ℝ)^2
  history : Scheduled U J B tape n C

def start (U : ℝ) (J : ℕ) (B : Board l A) (h : B.p = 0) : Memory U J B 0 B := by
  haveI : IsEmpty (Fin B.p) := by rw [h]; infer_instance
  exact ⟨Tape.blank d, fun i => isEmptyElim i, fun i => isEmptyElim i,
    by simp [ids, Tape.blank], fun i => isEmptyElim i, by simp, .initial⟩

variable {S : State d ι} {N : Matrix ι d ℝ}

/-- One extension of the tape and the mapping of every row to its
persistent identifier. -/
structure Request (W : Tape d) (n : ℕ) (S : State d ι) (N : Matrix ι d ℝ) where
  out : Tape d
  past : W.Preserves out n
  key : ι → ℕ
  inj : Function.Injective key
  active : out.H.active (n+1) = ids key
  normal : ∀ i, N i = out.V (key i)
  logWeight : ∀ i, out.H.u (n+1) (key i) = -2 * Real.log (S.s i)

omit [DecidableEq d] in
theorem Request.fit (R : Request W n S N) :
    Fits (R.out.H.active (n+1)) R.out.V (R.out.H.u (n+1)) S N := by
  rw [R.active]
  let k : ι → ↥(ids R.key) := fun i => ⟨R.key i, mem_ids.mpr ⟨i,rfl⟩⟩
  have hk : Function.Bijective k := by
    constructor
    · intro i j h
      exact R.inj (congrArg Subtype.val h)
    · intro j
      obtain ⟨i, hi⟩ := mem_ids.mp j.property
      exact ⟨i, Subtype.ext hi⟩
  exact ⟨Equiv.ofBijective k hk, R.normal, R.logWeight⟩

def request (mem : Memory U J B n C) (ch : Change C.N C.S.s N S.s)
    (size : (Fintype.card ι : ℝ) * β ≤ Fintype.card d + β) :
    Request mem.tape n S N := by
  have hb : ∀ i, mem.key i < n := fun i => mem.tape.born n _ (by
    rw [mem.active]; exact mem_ids.mpr ⟨i,rfl⟩)
  let L := label ch mem.key mem.tape.V mem.inj hb mem.normal
  let out := mem.tape.push n (ids L.key) (weights L.key S.s) L.vec
    (by intro j hj; obtain ⟨i,rfl⟩ := mem_ids.mp hj; exact L.fresh i)
    (by rw [ids_card L.inj]; exact size)
    (by rw [mem.active]; exact L.single)
    (by
      intro j hj h
      obtain ⟨i,rfl⟩ := mem_ids.mp hj
      obtain ⟨k,hk,_⟩ := L.retained i h
      rw [mem.active]
      exact mem_ids.mpr ⟨k,hk⟩)
    (by rw [mem.active]; exact L.movement _ mem.inj hb mem.movement)
  refine ⟨out, ⟨?_, ?_, L.old⟩, L.key, L.inj, ?_, L.normal, ?_⟩
  · intro t ht
    simp only [out, Tape.push, if_pos ht]
  · intro t ht
    simp only [out, Tape.push, if_pos ht]
  · simp [out, Tape.push]
  · intro i
    simp [out, Tape.push, weights_apply L.inj]

def online (hl : ∀ j, 0 < l j) (hA : 0 ≤ A)
    (U : ℝ) (J : ℕ) (B : Board l A) (n : ℕ) (C : Board l A) (mem : Memory U J B n C) :
    Driver U C (Memory U J B (n+1)) := by
  intro ι inst S N ch ref size
  let R := request (S := S) mem ch size
  refine ⟨R.out.model J (n+1) l S.z (capK A S.h), ?_, ?_⟩
  · obtain ⟨e,hN,hs⟩ := R.fit
    exact R.out.H.center_model R.out.V J (n+1) e hN hs hl hA
  · intro T p e result hc space
    refine ⟨R.out, R.key ∘ e, R.inj.comp e.injective, ?_, fun i => R.normal (e i), ?_,
      .next (mem.history.lift R.past) e ch ref R.fit result hc space⟩
    · rw [R.active]
      ext k
      simp only [mem_ids, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩, fun ⟨j,hj⟩ => ⟨e j,hj⟩⟩
    · have h := drift hl hA result
      have he := e.sum_comp fun i => (-2 * Real.log (T.s i) - -2 * Real.log (S.s i))^2
      simp only [reState, Function.comp_apply, R.logWeight]
      exact he.trans_le h

/-- The number of dyadic levels is fixed throughout the run. -/
def execute (hl : ∀ j, 0 < l j) (hU : 0 < U) (hA : 0 ≤ A)
    (J : ℕ) (f : Policy d) (B : Board l A) (h : B.p = 0) (fuel : ℕ) :
    Output hl U hA f B fuel (Memory U J B) :=
  loopWith hl hA hU f B (online hl hA U J B) (start U J B h) fuel

end Feasibility.Edits.Controller
