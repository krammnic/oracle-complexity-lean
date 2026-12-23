import Feasibility.FreeOraclesFinal

/-!
A finite query search with a new vector at each iteration. In contrast
to a fixed oracle it may use different vectors on repeated queries.
The recorded list contains only the domain-valid queries. Its time
indices refer to the unfiltered iteration slots, including domain cuts.
-/

noncomputable section
namespace Feasibility.FreeBatch
open Free Reductions Profile Matrix
open scoped RealInnerProductSpace Matrix
variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
    {D G δ τ r l : ℝ} {u y : V d} {f : V d → ℝ}

abbrev Transcript (d : Type) := List (ℕ × V d)

def action (D : ℝ) (q g : V d) : V d := if ‖q‖ ≤ D then inward g else inward q

def record (D : ℝ) (i : ℕ) (q : V d) (L : Transcript d) : Transcript d :=
  if ‖q‖ ≤ D then (i,q) :: L else L

def walk (D : ℝ) (g : ℕ → V d) : ℕ → ℕ → {ι : Type} → [Fintype ι] →
    Data d ι → Transcript d
  | _, 0, _, _, _ => []
  | i, k+1, _, _, P =>
    let q := unpack P.pick
    let a := action D q (g i)
    record D i q (if h : (⇑a) = 0 then []
      else walk D g (i+1) k (P.insert P.pick (⇑a) h))

variable {g : ℕ → V d}

omit [DecidableEq d] in
theorem tail_mem {i : ℕ} {q : V d} {L : Transcript d} {a : ℕ × V d} (ha : a ∈ L) :
    a ∈ record D i q L := by
  unfold record
  split
  · exact List.mem_cons_of_mem _ ha
  · exact ha

def Bounded (i k : ℕ) (D : ℝ) (L : Transcript d) : Prop :=
  L.length ≤ k ∧ (L.map Prod.fst).Nodup ∧ ∀ a ∈ L, i ≤ a.1 ∧ a.1 < i+k ∧ ‖a.2‖ ≤ D

omit [DecidableEq d] in
private theorem record_bound {i k : ℕ} {q : V d} {L : Transcript d}
    (h : Bounded (i+1) k D L) : Bounded i (k+1) D (record D i q L) := by
  obtain ⟨hl,hn,hp⟩ := h
  have hh (a) (ha : a ∈ L) : i ≤ a.1 ∧ a.1 < i+(k+1) ∧ ‖a.2‖ ≤ D := by
    obtain ⟨h₁,h₂,h₃⟩ := hp a ha
    exact ⟨by omega,by omega,h₃⟩
  unfold record
  split
  next hq =>
    refine ⟨Nat.succ_le_succ hl, List.nodup_cons.mpr ⟨?_,hn⟩, ?_⟩
    · intro he
      obtain ⟨a,ha,he⟩ := List.mem_map.mp he
      exact (Nat.ne_of_gt (hp a ha).1) he
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.succ_pos _),hq⟩
      · exact hh a ha
  · exact ⟨hl.trans (Nat.le_succ _), hn, hh⟩

theorem walk_bound (i k : ℕ) (P : Data d ι) : Bounded i k D (walk D g i k P) := by
  induction k generalizing i ι with
  | zero => simp [walk,Bounded]
  | succ k ih =>
    rw [walk]
    apply record_bound
    split
    · simp [Bounded]
    · exact ih _ _

/-- At time j the point and the decision to request samples depend only on
strictly earlier responses, even if an earlier zero has stopped the run. -/
theorem past {g' : ℕ → V d} {j : ℕ} (hj : ∀ t < j, g t = g' t)
    (i k : ℕ) (P : Data d ι) (x : V d) :
    (j,x) ∈ walk D g i k P ↔ (j,x) ∈ walk D g' i k P := by
  induction k generalizing i ι with
  | zero => simp [walk]
  | succ k ih =>
    by_cases h : i < j
    · rw [walk,walk,hj i h]
      simp only [record]
      split <;> (try simp only [List.mem_cons]) <;> split
      · rfl
      · rw [ih]
      · rfl
      · rw [ih]
    · have hnot (a : ℕ → V d) (P' : Data d (ι ⊕ Unit)) :
          (j,x) ∉ walk D a (i+1) k P' :=
        fun hx => h ((walk_bound (i+1) k P').2.2 _ hx).1
      rw [walk,walk]
      simp only [record]
      split <;> (try simp only [List.mem_cons]) <;> split <;> split <;> simp [hnot]

/-- Comparison with the point u when all recorded queries have large error.
The induction verifies progress of the actual dependent row insertions. -/
private theorem impossible (i k : ℕ) (P : Data d ι)
    (hn : 0 < (Fintype.card d : ℝ)) (hr : 0 < r)
    (hl : l = C/(D^2/(Fintype.card d:ℝ)+r^2))
    (hu : ‖u‖ ≤ D) (hc : admissible P l r u)
    (hb : P.live (gain*Fintype.card ι))
    (hball : ∀ z, ‖z-u‖ ≤ r → ‖z‖ ≤ D ∧ f z - f y ≤ δ)
    (hbad : ∀ a ∈ walk D g i k P, Inexact.Approx f D τ a.2 (g a.1) ∧ δ+τ < f a.2 - f y) :
    (Fintype.card ι:ℝ) + k < 100*C/gain*(1+cost (Fintype.card d) (D^2/r^2)) := by
  induction k generalizing ι i with
  | zero => simpa using final_bound P _ hn hr hl hu hc hb
  | succ k ih =>
    let q := unpack P.pick
    let a := action D q (g i)
    rw [walk] at hbad
    have hinside (hq : ‖q‖ ≤ D) :
        Inexact.Approx f D τ q (g i) ∧ δ+τ < f q - f y := by
      apply hbad (i,q)
      simp [record, q] at hq ⊢
      simp [hq]
    have hrow : Inexact.Row f D τ q a := by
      by_cases hq : ‖q‖ ≤ D
      · exact Or.inr ⟨hq,_,(hinside hq).1, if_pos hq⟩
      · exact Or.inl ⟨lt_of_not_ge hq,if_neg hq⟩
    have hp (z) (hz : ‖z-u‖ ≤ r) :=
      Inexact.preserves hrow (fun h => (hinside h).2) (hball z hz).1 (hball z hz).2
    have hunit := (hp u (by rw [sub_self,norm_zero]; exact hr.le)).1
    have hm := ball_margin hr.le hunit (fun z hz => (hp z hz).2)
    have hne : (⇑a) ≠ 0 := by
      intro he
      have hh : a = 0 := by ext j; exact congrFun he j
      rw [hh,norm_zero] at hunit
      exact zero_ne_one hunit
    let P' := P.insert P.pick (⇑a) hne
    have hb' : P'.live (gain * Fintype.card (ι ⊕ Unit)) := by
      rw [Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      exact P.advanced hb _ hne
    have hc' : admissible P' l r u := by
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hc
      refine ⟨h1,h2,h3,h4,?_,?_⟩
      · rintro (j|j)
        · exact h5 j
        · exact hunit
      · unfold P'
        rw [P.inserted_slack]
        rintro (j|j)
        · exact h6 j
        · change P.width P.pick (⇑a) + r ≤ P.width P.pick (⇑a) +
            (⇑a) ⬝ᵥ ((⇑u) - P.pick)
          rw [dot, show unpack ((⇑u) - P.pick) = u-q by rfl]
          exact add_le_add_left hm _
    have ht := ih (i+1) P' hc' hb' (by
      intro t ht
      apply hbad
      apply tail_mem
      rw [dif_neg hne]
      exact ht)
    rw [Fintype.card_sum,Fintype.card_unit,Nat.cast_add,Nat.cast_one] at ht
    rw [Nat.cast_succ]; linarith only [ht]

def rounds (n D G δ : ℝ) : ℕ := budget n (D^2/((δ/4)/(2*G))^2)

theorem rounds_bound {n : ℝ} (hn : 0 < n) (hG : 0 < G) (hδ : 0 < δ) (D : ℝ) :
    0 < rounds n D G δ ∧
    (rounds n D G δ : ℝ) ≤ 64*factor*(1+cost n ((G*D/δ)^2)) := by
  let v := D^2/((δ/4)/(2*G))^2
  have hv : 0 ≤ v := by unfold v; positivity
  have hc := cost_nonneg hn hv
  constructor
  · have hh := budget_ge n v
    have hg : 0 < 100*C/gain*(1+cost n v) := by unfold C gain; positivity
    exact_mod_cast hg.trans_le hh
  · apply (budget_le hn hv).trans
    have hp : cost n v ≤ 64*cost n ((G*D/δ)^2) := by
      let x := (G*D/δ)^2/n
      have hx : 0 ≤ x := by unfold x; positivity
      have he : v/n = 64*x := by unfold v x; field_simp; ring
      have hm : 1+64*x ≤ (1+x)^64 := by
        simpa using one_add_mul_le_pow (by linarith : -2 ≤ x) 64
      have hh := Real.log_le_log (by positivity : 0 < 1+64*x) hm
      rw [Real.log_pow] at hh
      norm_num at hh
      unfold cost
      rw [he]
      change n*Real.log (1+64*x) ≤ 64*(n*Real.log (1+x))
      linarith only [mul_le_mul_of_nonneg_left hh hn.le]
    rw [mul_comm 64, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ factor_pos.le
    linarith only [hp]

def queries (D G δ : ℝ) (g : ℕ → V d) : Transcript d :=
  let n := (Fintype.card d : ℝ)
  let l := C/(D^2/n+((δ/4)/(2*G))^2)
  if h : 0 < l then walk D g 0 (rounds n D G δ) (init l h) else []

theorem queries_bound (D G δ : ℝ) (g : ℕ → V d) :
    Bounded 0 (rounds (Fintype.card d) D G δ) D (queries D G δ g) := by
  unfold queries
  dsimp only
  split
  · exact walk_bound _ _ _
  · simp [Bounded]

theorem queries_past {g' : ℕ → V d} {j : ℕ} (hj : ∀ t < j, g t = g' t)
    (D G δ : ℝ) (x : V d) :
    (j,x) ∈ queries D G δ g ↔ (j,x) ∈ queries D G δ g' := by
  unfold queries
  dsimp only
  split
  · exact past hj _ _ _ _
  · rfl

/-- All in-domain replies only have to be valid at their actual query,
with no agreement assumption on repeated points. -/
theorem deterministic (hn : 0 < (Fintype.card d : ℝ)) (hG : 0 < G) (hδ : 0 < δ)
    (hsmall : δ < G*D) (hy : ‖y‖ ≤ D) (hf : Regular f G D)
    (h : ∀ a ∈ queries D G δ g, Inexact.Approx f D (3*δ/4) a.2 (g a.1)) :
    ∃ a ∈ queries D G δ g, f a.2 - f y ≤ δ := by
  by_contra! hbad
  let n := (Fintype.card d : ℝ)
  let r := (δ/4)/(2*G)
  let l := C/(D^2/n+r^2)
  have hr : 0 < r := by unfold r; positivity
  have hl : 0 < l := by unfold l n C; positivity
  have ht : δ/4 < G*D := by linarith
  obtain ⟨hu,hball⟩ := near_optimal_ball hy hG (by positivity : 0 < δ/4) ht hf
  let u := (1-r/D) • y
  have hc : admissible (init l hl) l r u :=
    ⟨rfl,by simp [Data.h,init,empty],rfl,rfl,fun i => i.elim,fun i => i.elim⟩
  have hb : (init (d:=d) l hl).live (gain*Fintype.card Empty) := by
    simpa using init_live (d:=d) hl
  have he := impossible (g:=g) (τ:=3*δ/4) 0 (rounds n D G δ)
    _ hn hr rfl hu hc hb hball (by
      intro a ha
      have hm : a ∈ queries D G δ g := by
        unfold queries
        dsimp only
        rw [dif_pos hl]
        exact ha
      exact ⟨h a hm,by linarith only [hbad a hm]⟩)
  rw [Fintype.card_eq_zero,Nat.cast_zero,zero_add] at he
  exact not_lt_of_ge (budget_ge _ _) he

end Feasibility.FreeBatch
