import Feasibility.EfficientLift
import Feasibility.SmoothTurn
import Feasibility.FreeSmoothAccess

/-!
# One iteration of the online smooth solver

A frame stores the candidate, objective cap, actual center, and the
inverse-maintenance memory. The comparator is proof data only. A
correction or deletion leaves the candidate and objective cap unchanged.
-/

noncomputable section
namespace Feasibility.Efficient.Lift
open Matrix Endpoint Progress Determinant Edits Edits.Controller
open Free (V Access)
open Free.Lift (dir spatial nonzero distance update oracle Can)
open scoped Matrix RealInnerProductSpace

structure Params (d : Type) [Fintype d] where
  o : V d
  lam : ℝ
  U : ℝ
  A : ℝ
  E : ℝ
  L : ℝ
  hl : 0 < lam
  hu : 0 < U
  ha : 0 ≤ A

variable {d : Type} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
theorem dim_pos (d : Type) [Fintype d] : 0 < Fintype.card (d ⊕ Unit) := Fintype.card_pos

structure Frame (P : Params d) where
  y : V d
  F : ℝ
  t : ℕ
  B : Board (liftedRidge (d:=d) P.lam P.U) P.A
  shape : Shape (F-P.E) B
  mem : Memory P.U (levels (dim_pos d)) (initial P.hu P.A P.lam) t B

variable {P : Params d}

def beginRun (P : Params d) : Frame P where
  y := P.o
  F := P.E-P.A
  t := 0
  B := initial P.hu P.A P.lam
  shape := ⟨fun i => Fin.elim0 i,fun p => by
    change (init d P.hu P.A).capAt p = _
    rw [init_cap]; ring⟩
  mem := start _ _ _ rfl

def theta (R : Frame P) := R.B.S.h / (R.B.S.h + P.A)

def query (R : Frame P) :=
  (1-theta R) • R.y + theta R • spatial P.o R.B.S.X

def dec (R : Frame P) := R.B.S.h - nextCap P.A R.B.S.h

def gain (R : Frame P) (a : ℝ × V d) := R.F-a.1 + ‖a.2‖^2/(2*P.L)

def decision (R : Frame P) (a : ℝ × V d) : Reply (d ⊕ Unit) :=
  if gain R a < theta R * R.B.S.h/2 then .insert (dir a.2) (nonzero a.2) else .lower

abbrev TurnAt (R : Frame P) (a : ℝ × V d) :=
  SmoothTurn (ridge_pos P.hl P.hu) P.U P.ha (fun _ _ => decision R a)
    (R.F-P.E) R.B (Memory P.U (levels (dim_pos d)) (initial P.hu P.A P.lam) (R.t+1))

def act (R : Frame P) (a : ℝ × V d) : TurnAt R a := by
  refine smoothAdvance (ridge_pos P.hl P.hu) P.hu P.ha _ _ _
    (online (ridge_pos P.hl P.hu) P.ha P.U _ _ R.t R.B R.mem) R.shape ?_ ?_
  · unfold decision
    split <;> simp
  · intro b hb h
    unfold decision at h
    split at h
    · cases h; rfl
    · contradiction

def applyTurn (R : Frame P) (a : ℝ × V d) (T : TurnAt R a) : Frame P := by
  cases T with
  | next C asks lowered link save law shape preserve =>
    refine ⟨if lowered then update R.y (query R) a.2 P.L (dec R / gain R a) else R.y,
      if lowered then R.F-dec R else R.F, R.t+1,C,?_,save⟩
    rw [show (if lowered then R.F-dec R else R.F)-P.E =
        (if lowered then R.F-P.E-dec R else R.F-P.E) by split <;> ring]
    exact shape

def step (R : Frame P) (a : ℝ × V d) := applyTurn R a (act R a)

def Good (R : Frame P) (f : V d → ℝ) (x : V d) (δ : ℝ) : Prop :=
  f R.y ≤ R.F ∧
  Valid (ridge_pos P.hl P.hu) P.U P.ha (target P.o x (f x+δ/2-P.E))
    (width P.A P.L δ) none R.t R.B

theorem dec_eq (R : Frame P) : dec R = w * theta R * R.B.S.h := by
  unfold dec nextCap theta
  rw [sub_sub_cancel]
  ring

theorem step_time (R : Frame P) (a : ℝ × V d) : (step R a).t = R.t + 1 := by
  unfold step
  cases act R a
  rfl

variable {f : V d → ℝ} {x : V d} {δ : ℝ}

theorem step_good (R : Frame P) (g : V d) (hv : Good R f x δ) (hδ : 0 < δ)
    (hL : 0 < P.L) (hc : ConvexOn ℝ Set.univ f)
    (hs : ∀ b, f (query R) + ⟪g,b-query R⟫ ≤ f b)
    (hu : ∀ a, f (query R + a) ≤ f (query R) + ⟪g,a⟫ + P.L/2*‖a‖^2) :
    Good (step R (f (query R),g)) f x δ := by
  let a := (f (query R),g)
  have hh := R.B.S.hpos
  have ha := P.ha
  have ht : 0 < theta R := by unfold theta; positivity
  have hsl : R.B.S.h = R.F - (P.E + R.B.S.X (.inr ())) := by
    have h := R.shape.cap R.B.S.X
    rw [State.capAt,sub_self,dotProduct_zero,add_zero] at h
    linarith
  have hag : Agrees (target P.o x (f x+δ/2-P.E)) (width P.A P.L δ) none
      R.B.S.X (decision R a) := by
    unfold decision
    split
    · rename_i he
      have hm : δ/2 + ‖g‖ * Real.sqrt (P.A/P.L) ≤
          dir g ⬝ᵥ (target P.o x (f x+δ/2-P.E) - R.B.S.X) := by
        rw [distance]
        exact Smooth.insertion_margin hL hh ha (show theta R = _ from rfl) hsl
          (show query R = _ from rfl) hv.1 hs he
      change 0 ≤ dir g ⬝ᵥ _ ∧ width _ _ _ (dir g) ≤ _
      rw [width,normal_dir]
      exact ⟨le_trans (by positivity) hm,hm⟩
    · rfl
  have cap : decision R a = .lower →
      f (update R.y (query R) g P.L (dec R / gain R a)) ≤ R.F-dec R := by
    intro he
    have hm : theta R * R.B.S.h / 2 ≤ gain R a := by
      by_contra! h
      simp [decision,h] at he
    rw [dec_eq]
    exact (Smooth.cap_update hL wpos (by norm_num [w,c]) hh ht hc hv.1 hu rfl hm).2.2
  change Good (applyTurn R a (act R a)) _ _ _
  cases act R a with
  | next C asks lowered link save law shape preserve =>
    refine ⟨?_,preserve hv.2 (fun _ => hag)⟩
    cases lowered with
    | false => exact hv.1
    | true => exact cap (law.mp rfl).2

end Feasibility.Efficient.Lift
