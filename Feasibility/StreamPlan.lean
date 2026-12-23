import Feasibility.FreeOraclesPolicy
import Feasibility.MeasureLipTypes

/-! # Decision trees on arbitrary streams of replies

The tree sees only the strict prefix preceding a query. After termination
the query is absent. A stream need not come from a consistent oracle.
-/
noncomputable section
namespace Feasibility.Free.Plan
variable {X A Y Z : Type} {allowed : X → Prop}

def feed : Plan allowed A Y → (ℕ → A) → Y × ℕ
  | .leaf y, _ => (y,0)
  | .ask _ _ next, s =>
    let r := (next (s 0)).feed (fun i => s (i+1))
    (r.1,r.2+1)

def query : Plan allowed A Y → (ℕ → A) → ℕ → Option X
  | .leaf _, _, _ => none
  | .ask q _ _, _, 0 => some q
  | .ask _ _ next, s, i+1 => (next (s 0)).query (fun j => s (j+1)) i

theorem query_prefix (p : Plan allowed A Y) (s r : ℕ → A) (i : ℕ)
    (h : ∀ j < i, s j = r j) : p.query s i = p.query r i := by
  induction p generalizing s r i with
  | leaf => rfl
  | ask q hq next ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [query,h 0 (Nat.zero_lt_succ i)]
      exact ih _ _ _ _ (fun j hj => h _ (Nat.succ_lt_succ hj))

def seq : Plan allowed A Y → (Y → Plan allowed A Z) → Plan allowed A Z
  | .leaf y, f => f y
  | .ask q hq next, f => .ask q hq (fun a => (next a).seq f)

theorem eval_seq (p : Plan allowed A Y) (f : Y → Plan allowed A Z) (F : X → A) :
    (p.seq f).eval F = ((f (p.eval F).1 |>.eval F).1,
      (p.eval F).2 + (f (p.eval F).1 |>.eval F).2) := by
  induction p with
  | leaf y => simp [seq,eval]
  | ask q hq next ih => simp only [seq,eval,ih,Nat.add_right_comm _ 1]

def rest (p : Plan allowed A Y) (s : ℕ → A) (i : ℕ) := s (i + (p.feed s).2)

theorem feed_seq (p : Plan allowed A Y) (f : Y → Plan allowed A Z) (s : ℕ → A) :
    (p.seq f).feed s = (((f (p.feed s).1).feed (p.rest s)).1,
      (p.feed s).2 + ((f (p.feed s).1).feed (p.rest s)).2) := by
  unfold rest
  induction p generalizing s with
  | leaf y => simp [seq,feed]
  | ask q hq next ih => simp only [seq,feed,ih,Nat.add_assoc,Nat.add_comm 1]

theorem query_seq (p : Plan allowed A Y) (f : Y → Plan allowed A Z) (s : ℕ → A) (i : ℕ) :
    (p.seq f).query s i = if i < (p.feed s).2 then p.query s i
      else (f (p.feed s).1).query (p.rest s) (i - (p.feed s).2) := by
  unfold rest
  induction p generalizing s i with
  | leaf y => simp [seq,feed]
  | ask q hq next ih =>
    cases i with
    | zero => simp [query,seq,feed]
    | succ i => simp only [query,seq,feed,ih,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub,
        Nat.add_assoc]

variable {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace Y] {p : T → Plan allowed A Y}

/-- Jointly observable query decisions, output and exact stopping time. -/
structure Joint (p : T → Plan allowed A Y) : Prop where
  result : Measurable (fun z : T × (ℕ → A) => (p z.1).feed z.2)
  queries : ∀ i, Measurable (fun z : T × (ℕ → A) => (p z.1).query z.2 i)

theorem Joint.comp (hp : Joint p) {f : U → T} (hf : Measurable f) :
    Joint (fun u => p (f u)) :=
  ⟨hp.result.comp ((hf.comp measurable_fst).prodMk measurable_snd),
    fun i => (hp.queries i).comp ((hf.comp measurable_fst).prodMk measurable_snd)⟩

theorem Joint.atIndex (hp : Joint p) {t : U → T} {s : U → ℕ → A} {i : U → ℕ}
    (ht : Measurable t) (hs : Measurable s) (hi : Measurable i) :
    Measurable (fun u => (p (t u)).query (s u) (i u)) := by
  have hh : Measurable (fun z : (T × (ℕ → A)) × ℕ => (p z.1.1).query z.1.2 z.2) :=
    measurable_from_prod_countable hp.queries
  exact hh.comp ((ht.prodMk hs).prodMk hi)

theorem Joint.remaining (hp : Joint p) :
    Measurable (fun s : T × (ℕ → A) => (p s.1).rest s.2) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  have hh : Measurable (fun u : (ℕ → A) × ℕ => u.1 u.2) :=
    measurable_from_prod_countable fun _ => measurable_id.eval
  exact hh.comp (measurable_snd.prodMk (measurable_const.add hp.result.snd))

end Feasibility.Free.Plan
