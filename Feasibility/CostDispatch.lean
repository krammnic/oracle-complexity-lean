import Feasibility.ControllerCost
import Feasibility.ControllerQuota

/-!
# A concrete preemptive allocation for the controller's jobs

Round each job's charge up to a number of unit operations. Position i in
that job is assigned the quotient and remainder of i by its slot quota.
The proof includes an empty charge or quota, readiness of the parent,
and the ordered merge of row identifiers at launch.

The price c should dominate one scalar operation and the two square-block
primitives. A lower bound of one is used for setup accounting here.
-/

noncomputable section
namespace Feasibility.Schedule.Dispatch

/-- The quantity whose real cast is the quota of a period-2^j job. -/
def tickets (j : ℕ) (b : ℝ) := ⌈b / (2:ℝ)^j⌉₊

/-- Slot number and zero-based position reserved within the level. -/
def position (j t : ℕ) (b : ℝ) (i : ℕ) :=
  (t + i / tickets j b, i % tickets j b)

theorem unique (j t : ℕ) (b : ℝ) : Function.Injective (position j t b) := by
  intro i k h
  have hq : i / tickets j b = k / tickets j b :=
    Nat.add_left_cancel (congrArg Prod.fst h)
  have hr : i % tickets j b = k % tickets j b := congrArg Prod.snd h
  exact (Nat.mod_add_div i (tickets j b)).symm.trans (by rw [hq,hr,Nat.mod_add_div])

theorem ordered (j t : ℕ) (b : ℝ) {i k : ℕ} (h : i < k) :
    (position j t b i).1 < (position j t b k).1 ∨
    (position j t b i).1 = (position j t b k).1 ∧ (position j t b i).2 < (position j t b k).2 := by
  have hq : i / tickets j b ≤ k / tickets j b := Nat.div_le_div_right h.le
  rcases hq.eq_or_lt with he|hl
  · right
    refine ⟨congrArg (t + ·) he, ?_⟩
    change i % tickets j b < k % tickets j b
    have hi := Nat.mod_add_div i (tickets j b)
    rw [he] at hi
    have hk := Nat.mod_add_div k (tickets j b)
    omega
  · exact Or.inl (Nat.add_lt_add_left hl _)

theorem start_eq {t u k : ℕ} (hk : 0 < k) (ht : k ∣ t) (lo : t ≤ u) (hi : u < t+k) :
    start u k = t := by
  obtain ⟨ha,hb,hc⟩ := start_spec u k hk
  rcases lt_trichotomy (start u k) t with h|h|h
  · have := disjoint_jobs ha ht h
    omega
  · exact h
  · have := disjoint_jobs ht ha h
    omega

/-- Every possible elementary operation in the charged job fits. Moreover
the global scheduler identifies that same job from its slot alone. -/
theorem fits {j t : ℕ} {w b : ℝ} (ht : 2^j ∣ t) (hw : w ≤ (2:ℝ)^j * quota j b)
    (i : Fin ⌈w⌉₊) :
    let a := position j t b i.val
    t ≤ a.1 ∧ a.1 < t+2^j ∧ start a.1 (2^j) = t ∧ a.2 < tickets j b := by
  have h : ⌈w⌉₊ ≤ 2^j * tickets j b := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact hw
  have hi := i.isLt.trans_le h
  have hq : 0 < tickets j b := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hi
    exact Nat.not_lt_zero _ hi
  have hstart : t ≤ t + i.val / tickets j b := Nat.le_add_right _ _
  have hend := Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul hq).mpr hi) t
  exact ⟨hstart,hend,start_eq (by positivity) ht hstart hend,Nat.mod_lt _ hq⟩

/-- Two operations at a given level can never occupy the same position,
even if they belong to different launches with different quotas. -/
theorem no_collision {j t t' : ℕ} {w w' : ℝ} {b : ℕ → ℝ}
    (ht : 2^j ∣ t) (ht' : 2^j ∣ t')
    (hw : w ≤ (2:ℝ)^j * quota j (b t)) (hw' : w' ≤ (2:ℝ)^j * quota j (b t'))
    (i : Fin ⌈w⌉₊) (k : Fin ⌈w'⌉₊)
    (he : position j t (b t) i.val = position j t' (b t') k.val) :
    t = t' ∧ i.val = k.val := by
  have h := (fits ht hw i).2.2.1
  rw [he, (fits ht' hw' k).2.2.1] at h
  subst t'
  exact ⟨rfl, unique j t _ he⟩

/-- Startup aside, every operation of the parent precedes the first
slot of the child. -/
theorem parent_ready {j t : ℕ} {w b : ℝ}
    (hw : w ≤ (2:ℝ)^(j+1) * quota (j+1) b)
    (hp : parent t (2^j) ≠ 0) (i : Fin ⌈w⌉₊) :
    (position (j+1) (parent t (2^j)) b i.val).1 < t := by
  obtain ⟨ht,ha,_⟩ := parent_spec t (2^j) (by positivity)
  rw [show 2*2^j = 2^(j+1) by rw [pow_succ,mul_comm]] at ht ha
  exact (fits ht hw i).2.1.trans_le (ha.resolve_left hp)

open Finset

/-- In an increasing merge, membership of the next identifier in each
remaining list can be tested by comparing with that list's head. -/
theorem head_test {I K : Finset ℕ} (h : I ⊆ K) (hi : I.Nonempty) (hk : K.Nonempty) :
    K.min' hk ∈ I ↔ K.min' hk = I.min' hi := by
  constructor
  · intro ha
    exact le_antisymm (min'_le K _ (h (min'_mem I hi))) (min'_le I _ ha)
  · intro he
    rw [he]
    exact min'_mem I hi

/-- Consuming both equal heads removes exactly the identifier being
processed. -/
theorem merge_step (I K : Finset ℕ) (a : ℕ) :
    I.erase a ∪ K.erase a = (I ∪ K).erase a := by
  ext i
  simp only [mem_erase, mem_union]
  tauto

/-- Charge 30 scalar operations per distinct identifier, with one extra
record for the job header. This allowance is for scalar tests, metadata,
and references. Matrix copies belong to the corresponding job. -/
def launch (I K : Finset ℕ) : ℝ := 30 * (((I ∪ K).card : ℝ) + 1)

theorem launch_le {I K : Finset ℕ} {n R c : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ R)
    (hc : 1 ≤ c) (hi : (I.card : ℝ) ≤ R*n) (hk : (K.card : ℝ) ≤ R*n) :
    launch I K ≤ 30 * coeff c R * n := by
  have hu : ((I ∪ K).card : ℝ) ≤ I.card + (K.card : ℝ) := by
    exact_mod_cast card_union_le I K
  have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ (R+1)*n by positivity)
  unfold launch coeff
  linarith only [hu,hi,hk,hn,h,mul_nonneg hr (by linarith : 0 ≤ n)]

end Feasibility.Schedule.Dispatch

namespace Feasibility.Edits.Controller
open Matrix Schedule
open Schedule.Dispatch

variable {d : Type*} [Fintype d] [DecidableEq d] {l : d → ℝ} {U A c : ℝ}
    {n : ℕ} {B C : Board l A} {W : Tape d} {hd : 0 < Fintype.card d}

def Tape.jobBound (W : Tape d) (c : ℝ) (J j t : ℕ) :=
  let price := 30 * Schedule.coeff c Tape.rowFactor
  if j = J then rebuild price (Fintype.card d)
  else batch price (Fintype.card d) (W.H.job (J-(j+1)) j t) j

theorem Budget.cover (H : Budget U B W hd c n C) {j : ℕ} (hj : j ≤ levels hd) (t : ℕ) :
    (W.H.record (diagonal l) W.V c hd (levels hd-j) j t).work ≤
      (2:ℝ)^j * quota j (W.jobBound c (levels hd) j t) := by
  unfold Tape.jobBound
  dsimp only
  rcases hj.eq_or_lt with h|h
  · subst j
    rw [if_pos rfl, Nat.sub_self]
    exact H.rebuilds t
  · rw [if_neg h.ne]
    exact H.batches j h t

/-- Actual controller record charges admit the explicit slot assignment.
This applies equally to top-level rebuilds and both update branches. -/
theorem Budget.dispatch (H : Budget U B W hd c n C) {j t : ℕ} (hj : j ≤ levels hd)
    (ht : 2^j ∣ t)
    (i : Fin ⌈(W.H.record (diagonal l) W.V c hd (levels hd-j) j t).work⌉₊) :
    let b := W.jobBound c (levels hd) j t
    let a := position j t b i.val
    t ≤ a.1 ∧ a.1 < t+2^j ∧ Schedule.start a.1 (2^j) = t ∧ a.2 < tickets j b :=
  fits ht (H.cover hj t) i

omit [DecidableEq d] in
theorem Tape.launch_setup (W : Tape d) (hd : 0 < Fintype.card d) (hc : 1 ≤ c) (u : ℕ) :
    (∑ j ∈ Finset.range (levels hd + 1),
      launch (W.H.active (parent u (2^j))) (W.H.active u)) ≤
    (levels hd + 1 : ℝ) * (30 * Schedule.coeff c Tape.rowFactor * Fintype.card d) := by
  have h (j : ℕ) := launch_le (show 1 ≤ (Fintype.card d : ℝ) by exact_mod_cast hd)
    Tape.factor_nonneg hc (W.row_bound hd (parent u (2^j))) (W.row_bound hd u)
  refine (Finset.sum_le_sum (s := Finset.range (levels hd + 1)) (fun j _ => h j)).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, le_refl]

end Feasibility.Edits.Controller

namespace Feasibility.Edits.Controller
open Matrix Schedule Schedule.Dispatch Determinant Endpoint

variable {d : Type*} [Fintype d]

/-- All reserved unit-operation positions in slot u plus the setup
allowance, pessimistically assuming every level is launching. -/
def Tape.reserved (W : Tape d) (hd : 0 < Fintype.card d) (c : ℝ) (u : ℕ) :=
  (∑ j ∈ Finset.range (levels hd + 1),
    (tickets j (W.jobBound c (levels hd) j (Schedule.start u (2^j))) : ℝ)) +
  ∑ j ∈ Finset.range (levels hd + 1),
    launch (W.H.active (parent u (2^j))) (W.H.active u)

theorem Tape.reserved_le (W : Tape d) (hd : 0 < Fintype.card d) {c : ℝ} (hc : 1 ≤ c)
    (u : ℕ) :
    W.reserved hd c u ≤
      W.H.slot (levels hd) u (30 * Schedule.coeff c Tape.rowFactor) (Fintype.card d) := by
  unfold reserved Schedule.Trace.slot
  refine add_le_add ?_ (W.launch_setup hd hc u)
  rw [Finset.sum_range_succ]
  refine le_of_eq (congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_)
  · intro j hj
    simp only [Tape.jobBound, if_neg (Finset.mem_range.mp hj).ne]
    rfl
  · simp only [Tape.jobBound, if_true]
    rfl

variable [DecidableEq d]

/-- Shared startup inverse for all time-zero references and the empty
reference bank. Charge one division for each diagonal entry and even
a full dense array initialization. -/
def initialInverse (l : d → ℝ) : Block.Charged (Matrix d d ℝ) :=
  ⟨diagonal (fun i => (l i)⁻¹), (Fintype.card d : ℝ) + (Fintype.card d : ℝ)^2⟩

theorem initialInverse_value {l : d → ℝ} (hl : ∀ i, 0 < l i) :
    (initialInverse l).value = (diagonal l)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  simp only [initialInverse, diagonal_mul_diagonal, mul_inv_cancel₀ (hl _).ne', diagonal_one]

theorem initialInverse_bank {l : d → ℝ} (hl : ∀ i, 0 < l i) :
    (initialInverse l).value =
      (Bank.data l (slackRows (empty l).N (empty l).S.r)).inv := by
  have he : slackRows (empty l).N (empty l).S.r = 0 := by ext i; exact Fin.elim0 i
  rw [initialInverse_value hl, he]
  simp [Bank.data, Determinant.gram]

theorem initialInverse_record {l : d → ℝ} (hl : ∀ i, 0 < l i) (W : Tape d)
    (hd : 0 < Fintype.card d) (c : ℝ) (r j : ℕ) :
    (W.H.record (diagonal l) W.V c hd r j 0).value = (initialInverse l).value := by
  rw [W.H.record_value W.V c hd (Woodbury.diagonal_positive hl),
    W.H.snapshot_zero, initialInverse_value hl]

theorem initialInverse_work (l : d → ℝ) (hd : 0 < Fintype.card d) :
    (initialInverse l).work ≤ 2 * (Fintype.card d : ℝ)^2 := by
  have h : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast hd
  simp only [initialInverse]
  nlinarith

end Feasibility.Edits.Controller

namespace Feasibility.Edits.Controller
open Matrix Schedule Determinant Endpoint Center

variable {d : Type*} [Fintype d] {c : ℝ}

theorem price_nonneg (hc : 1 ≤ c) : 0 ≤ 30 * Schedule.coeff c Tape.rowFactor := by
  have := Tape.factor_nonneg
  unfold Schedule.coeff
  positivity

/-- The arithmetic quota-search overhead is paid even when recomputed
for every occupied level at every slot. -/
def Tape.countWork (W : Tape d) (hd : 0 < Fintype.card d) (hc : 1 ≤ c) (u : ℕ) :=
  Search.work (price_nonneg hc) (Nat.cast_nonneg (Fintype.card d)) (levels hd)
    (fun j => W.H.job (levels hd - (j+1)) j (Schedule.start u (2^j)))

theorem Tape.countWork_le (W : Tape d) (hd : 0 < Fintype.card d) (hc : 1 ≤ c) (u : ℕ) :
    W.countWork hd hc u ≤
      20 * (constant (30 * Schedule.coeff c Tape.rowFactor) 1 + 2) *
        (Fintype.card d : ℝ)^2 := by
  obtain ⟨hlo,hhi⟩ := levels_spec hd
  exact Search.work_le (price_nonneg hc) (by exact_mod_cast hd) hlo hhi
    (fun j => W.H.job (levels hd - (j+1)) j (Schedule.start u (2^j)))
    (fun _ _ => W.H.valid _ _ _)

def Tape.fullAllowance (c : ℝ) := Tape.allowance c +
  20 * (constant (30 * Schedule.coeff c Tape.rowFactor) 1 + 2) + 2

variable [DecidableEq d] {l : d → ℝ} {A : ℝ} {ι : Type} [Fintype ι]

/-- Full allowance in the stated primitive-cost model. In addition to
the controller charge, include integer quota search and even initialization
of a new diagonal inverse in this very slot. `reserved_le` verifies that the
positions and identifier setup are covered by the slot term of `compute`. -/
theorem Tape.full_slot (W : Tape d) (hd : 0 < Fintype.card d) (hc : 1 ≤ c)
    (t : ℕ) (C : Board l A) (S : State d ι) (N : Matrix ι d ℝ)
    (R : RefEdit (slackRows C.N C.S.r) (slackRows N S.r))
    (e : ι ≃ ↥(W.H.active t)) (hN : ∀ i, N i = W.V (e i).val)
    (hs : ∀ i, W.H.u t (e i).val = -2 * Real.log (S.s i))
    (hl : ∀ i, 0 < l i) (hA : 0 ≤ A) :
    let F := compute W hd (levels hd) t c C S N R
    F.value = iter S l N A (W.model (levels hd) t l S.z (capK A S.h)) steps ∧
    F.work + W.countWork hd hc t + (initialInverse l).work ≤
      Tape.fullAllowance c * (Fintype.card d : ℝ)^2 := by
  haveI : Nonempty d := Fintype.card_pos_iff.mp hd
  have hc' := zero_le_one.trans hc
  obtain ⟨hlo,hhi⟩ := levels_spec hd
  obtain ⟨_, hv, hw⟩ := (W.costed hd _ hlo hhi l hl hc').2.2 t S N A e hN hs hA
  obtain ⟨ht,hr⟩ := R.cost hl hd hc' Tape.factor_nonneg C.active
  have he : (compute W hd (levels hd) t c C S N R).work ≤
      Tape.allowance c * (Fintype.card d : ℝ)^2 := by
    simp only [compute, ht]
    exact le_trans (add_le_add (add_le_add (add_le_add le_rfl hr) le_rfl) le_rfl) hw
  constructor
  · simp only [compute, ht]
    exact hv
  · unfold fullAllowance
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add he (W.countWork_le hd hc t)) (initialInverse_work l hd)

end Feasibility.Edits.Controller

namespace Feasibility.Edits.Controller
open Matrix Schedule Determinant Endpoint Center

variable {d : Type*} [Fintype d] [DecidableEq d] {l : d → ℝ} {A U c : ℝ}
    {n : ℕ} {B C : Board l A} {W : Tape d}

/-- In addition to retaining the actual post-edit states, record the
full charge at each step, including the quota counter. -/
inductive Accounted (U : ℝ) (B : Board l A) (W : Tape d)
    (hd : 0 < Fintype.card d) (hc : 1 ≤ c) : ℕ → Board l A → Prop
  | initial : Accounted U B W hd hc 0 B
  | next {n : ℕ} {C : Board l A} {ι : Type} [Fintype ι] {S T : State d ι}
      {N : Matrix ι d ℝ} {p : ℕ} (prior : Accounted U B W hd hc n C)
      (e : Fin p ≃ ι) (change : Change C.N C.S.s N S.s)
      (R : RefEdit (slackRows C.N C.S.r) (slackRows N S.r))
      (result : Result S l N U A (W.model (levels hd) (n+1) l S.z (capK A S.h)) T)
      (table : Bank.permute e (R.apply c (Bank.data l (slackRows C.N C.S.r))).value =
        Bank.data l (slackRows (reRows e N) (reState e T).r))
      (point : T.X = S.X + (compute W hd (levels hd) (n+1) c C S N R).value)
      (charge : (compute W hd (levels hd) (n+1) c C S N R).work +
        W.countWork hd hc (n+1) + (initialInverse l).work ≤
        Tape.fullAllowance c * (Fintype.card d : ℝ)^2)
      (center : (reState e T).Centered l (reRows e N) A)
      (space : (p : ℝ) * Progress.β ≤ Fintype.card d + Progress.β) :
      Accounted U B W hd hc (n+1) ⟨p, reState e T, reRows e N, center, space⟩

theorem Scheduled.accounted (hd : 0 < Fintype.card d) (hs : Scheduled U (levels hd) B W n C)
    (hl : ∀ i, 0 < l i) (hA : 0 ≤ A) (hc : 1 ≤ c) :
    Accounted U B W hd hc n C := by
  haveI : Nonempty d := Fintype.card_pos_iff.mp hd
  induction hs with
  | initial => exact .initial
  | @next n C ι _ S T N p prior e ch ref fit result center space ih =>
    obtain ⟨a,hN,hu⟩ := fit
    obtain ⟨hv,hw⟩ := W.full_slot hd hc (n+1) C S N ref a hN hu hl hA
    refine .next ih e ch ref result ?_ (result.position.trans (congrArg (S.X + ·) hv.symm))
      hw center space
    rw [(ref.cost hl hd (zero_le_one.trans hc) Tape.factor_nonneg C.active).1,
      Bank.permute_value]
    simp only [reState,result.reference]
    rfl

/-- No row-order, movement or local model hypotheses are supplied by
the caller. The online state contains the history needed for all slots. -/
theorem Memory.full_budget (hd : 0 < Fintype.card d) (m : Memory U (levels hd) B n C)
    (hl : ∀ i, 0 < l i) (hA : 0 ≤ A) (hc : 1 ≤ c) :
    Budget U B m.tape hd c n C ∧ Accounted U B m.tape hd hc n C ∧
    ∀ u, m.tape.reserved hd c u ≤ m.tape.H.slot (levels hd) u
      (30 * Schedule.coeff c Tape.rowFactor) (Fintype.card d) :=
  ⟨m.budget hd hl hA (zero_le_one.trans hc), m.history.accounted hd hl hA hc,
    m.tape.reserved_le hd hc⟩

end Feasibility.Edits.Controller
