import Feasibility.Controller

/-! # Finite iteration, query accounting and comparison from the empty center -/
noncomputable section
namespace Feasibility.Edits.Controller
open Matrix Determinant Progress Endpoint Center
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d] {l : d → ℝ} {U A : ℝ} {n : ℕ}

theorem Board.active [Nonempty d] (B : Board l A) :
    (B.p : ℝ) ≤ (1 + 1/β) * Fintype.card d := by
  have hb : 0 < β := by norm_num [β,w,c]
  have hd : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_right _ hb
  refine B.space.trans ?_
  calc
    _ ≤ (Fintype.card d : ℝ) + Fintype.card d * β :=
      add_le_add_left (le_mul_of_one_le_left hb.le hd) _
    _ = _ := by field_simp; ring

inductive Route (U : ℝ) (B : Board l A) : ℕ → Board l A → Prop
  | initial : Route U B 0 B
  | snoc {n : ℕ} {C F : Board l A} (prior : Route U B n C) (link : Link U C F) :
      Route U B (n+1) F

variable (hl : ∀ j, 0 < l j) (U : ℝ) (hA : 0 ≤ A)

structure Output (f : Policy d) (B : Board l A) (fuel : ℕ) (Aux : ℕ → Board l A → Type*) where
  C : Board l A
  edits : ℕ
  calls : ℕ
  spent : edits ≤ fuel
  budget : calls ≤ fuel
  stop : edits < fuel → f C.S.X C.S.h = .done
  route : Route U B edits C
  save : Aux edits C
  valid : ∀ {v δ b}, Valid hl U hA v δ b 0 B →
    (∀ X h, Agrees v δ b X (f X h)) → Valid hl U hA v δ b edits C

variable {U}

/-- One more unit of fuel lets the controller perform exactly one more
decision unless it already stopped. The stopping call itself is charged. -/
def tick (hU : 0 < U) {f : Policy d} {B : Board l A} {Aux : ℕ → Board l A → Type*}
    (driver : ∀ t C, Aux t C → Driver U C (Aux (t+1)))
    (P : Output hl U hA f B n Aux) : Output hl U hA f B (n+1) Aux := by
  by_cases h : P.edits < n
  · exact ⟨P.C, P.edits, P.calls, P.spent.trans (Nat.le_succ _),
      P.budget.trans (Nat.le_succ _), fun _ => P.stop h, P.route, P.save, P.valid⟩
  · have eq : P.edits = n := le_antisymm P.spent (le_of_not_gt h)
    cases advanceWith hl hU hA f P.C (driver _ _ P.save) with
    | done stop =>
      exact ⟨P.C, P.edits, P.calls+1, P.spent.trans (Nat.le_succ _), Nat.succ_le_succ P.budget,
        fun _ => stop, P.route, P.save, P.valid⟩
    | next C asks link save preserve =>
      refine ⟨C, P.edits+1, P.calls + asks.toNat, Nat.succ_le_succ P.spent, ?_,
        ?_, P.route.snoc link, save, ?_⟩
      · exact Nat.add_le_add P.budget (by cases asks <;> decide)
      · intro hu
        rw [eq] at hu
        exact False.elim ((lt_irrefl _) hu)
      · intro v δ b start ok
        exact preserve (P.valid start ok) (fun _ => ok _ _)

def loopWith (hU : 0 < U) (f : Policy d) (B : Board l A)
    {Aux : ℕ → Board l A → Type*} (driver : ∀ t C, Aux t C → Driver U C (Aux (t+1)))
    (start : Aux 0 B) : (fuel : ℕ) → Output hl U hA f B fuel Aux
  | 0 => ⟨B, 0, 0, le_rfl, le_rfl, fun h => False.elim ((lt_irrefl 0) h), .initial, start,
      fun h _ => h⟩
  | k+1 => tick hl hA hU driver (loopWith hU f B driver start k)

def loop (hU : 0 < U) (solver : Solver d) (f : Policy d) (B : Board l A) (fuel : ℕ) :
    Output hl U hA f B fuel (fun _ _ => Unit) :=
  loopWith hl hA hU f B (fun _ C _ => simple hl solver U C) () fuel

/-- The unit dummy cap and zero tangent used for separation. -/
def origin (d : Type*) : State d (Fin 0) where
  X := 0
  z := 0
  a := 0
  T := 0
  h := 1
  ρ := 0
  r := 0
  s := 0
  hpos := one_pos
  shift := fun i => Fin.elim0 i
  reference := fun i => Fin.elim0 i
  slack := fun i => Fin.elim0 i

def empty (l : d → ℝ) : Board l 0 where
  p := 0
  S := origin d
  N := 0
  center := by
    have hz : slackRows (0 : Matrix (Fin 0) d ℝ) 0 = 0 := Subsingleton.elim _ _
    simp [State.Centered, origin, gradient, hz, sq_nonneg]
  space := by
    have hb : 0 < β := by norm_num [β,w,c]
    simp only [Nat.cast_zero, zero_mul]
    positivity

theorem empty_valid (v : d → ℝ) (δ : (d → ℝ) → ℝ) :
    Valid hl 1 (le_refl 0) v δ (some 1) 0 (empty l) := by
  refine ⟨.start (origin d) (0 : Matrix (Fin 0) d ℝ) (empty l).center ?_ ?_, ⟨fun i => Fin.elim0 i, ?_⟩, le_rfl⟩
  · have hz : slackRows (0 : Matrix (Fin 0) d ℝ) 0 = 0 := Subsingleton.elim _ _
    have hd : (diagonal l).det ≠ 0 := (PosDef.diagonal hl).det_pos.ne'
    simp [empty, origin, State.value, potential, volume, hz, gram, hd, cap, ridgeSq]
  · simp [empty, origin, State.affineAt]
  · intro t ht
    simp [empty, origin, State.capAt, Option.some.inj ht]

/-- If no stopping reply is seen, the actual finite loop certifies the
comparison bound, row margins and both resource bounds. -/
theorem uncapped (solver : Solver d) (f : Policy d) (fuel : ℕ)
    (v : d → ℝ) (δ : (d → ℝ) → ℝ)
    (ok : ∀ X h, Agrees v δ (some 1) X (f X h)) :
    let P := loop hl (le_refl 0) one_pos solver f (empty l) fuel
    P.calls ≤ fuel ∧ (f P.C.S.X P.C.S.h = .done ∨
      (P.edits = fuel ∧ P.C.p ≤ fuel ∧
       (∀ i, P.C.S.ρ i + δ (P.C.N i) ≤ P.C.S.slackAt P.C.N v i) ∧
       α * fuel ≤ ridgeSq l v / 2 + volume l (slackRows P.C.N (P.C.S.slackAt P.C.N v)) +
        4*ξ^2/c)) := by
  let P := loop hl (le_refl 0) one_pos solver f (empty l) fuel
  refine ⟨P.budget, ?_⟩
  rcases P.spent.eq_or_lt with h|h
  · have hv := P.valid (empty_valid hl v δ) ok
    have hc := hv.extra.fixed 1 rfl
    have hu := hv.run.comparison one_pos (hc.symm ▸ one_pos)
    rw [hc, show cap 1 0 1 = 0 by norm_num [cap], add_zero, h] at hu
    exact Or.inr ⟨h, hv.count.trans P.spent, hv.extra.margin, hu⟩
  · exact Or.inl (P.stop h)

end Feasibility.Edits.Controller
