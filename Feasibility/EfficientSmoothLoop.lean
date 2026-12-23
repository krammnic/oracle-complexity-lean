import Feasibility.EfficientSmoothStep

/-!
# Smooth execution, query access, and the costed history
-/

noncomputable section
namespace Feasibility.Efficient.Lift
open Matrix Endpoint Progress Determinant Edits Edits.Controller
open Free (V Access)
open Free.Lift (oracle Can)
open scoped RealInnerProductSpace

variable {d : Type} [Fintype d] [DecidableEq d]
  {P : Params d} {δ D K n : ℝ} {x : V d} {f : V d → ℝ} {G : V d → V d}

def loop (O : V d → ℝ × V d) : ℕ → Frame P → Frame P
  | 0,R => R
  | k+1,R => loop O k (step R (O (query R)))

theorem loop_access (k : ℕ) (R : Frame P) :
    Can d (fun O => ((loop O k R).y,k)) := by
  induction k generalizing R with
  | zero => exact Access.done R.y
  | succ k ih =>
    exact Access.ask (allowed := fun _ => True) (A := ℝ × V d) (query R) trivial
      (fun a O => ((loop O k (step R a)).y,k)) (fun a => ih _)

theorem loop_time (O : V d → ℝ × V d) (k : ℕ) (R : Frame P) :
    (loop O k R).t = R.t + k := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih => rw [loop,ih,step_time]; omega

theorem loop_good (hδ : 0 < δ) (hL : 0 < P.L) (hc : ConvexOn ℝ Set.univ f)
    (hs : ∀ q b, f q + ⟪G q,b-q⟫ ≤ f b)
    (hu : ∀ q a, f (q + a) ≤ f q + ⟪G q,a⟫ + P.L/2*‖a‖^2)
    (k : ℕ) (R : Frame P) (hv : Good R f x δ) :
    Good (loop (oracle f G) k R) f x δ := by
  induction k generalizing R with
  | zero => exact hv
  | succ k ih =>
    exact ih _ (step_good R _ hv hδ hL hc (hs _) (hu _))

/-- All k iterations share the same tape and use a depth fixed before
the first call. The result concerns the executed loop, including edits
that did not change the candidate. -/
theorem loop_cost (O : V d → ℝ × V d) (P : Params d) (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    let R := loop O k (beginRun P)
    R.t = k ∧ Budget P.U (initial P.hu P.A P.lam) R.mem.tape (dim_pos d) a k R.B := by
  let R := loop O k (beginRun P)
  have ht : R.t = k := by rw [show R.t = _ from loop_time O k (beginRun P)]; exact Nat.zero_add _
  have h := R.mem.budget (dim_pos d) (ridge_pos P.hl P.hu) P.ha ha
  have he := congrArg (fun n => Budget P.U (initial P.hu P.A P.lam) R.mem.tape (dim_pos d) a n R.B) ht
  exact ⟨ht,he.mp h⟩

theorem accurate (P : Params d) (hd : n = Fintype.card d) (hn : 1 ≤ n)
    (hδ : 0 < δ) (hL : 0 < P.L) (hK : 0 < K)
    (hu : P.U = P.L*D^2) (hK2 : K^2 = P.U/δ) (ha : P.A = (n*K/(n+K))*δ)
    (hl : P.lam = scale / (D^2/n + P.A/P.L))
    (he : P.E = f P.o + P.A)
    (hq : (P.lam * ‖P.o-x‖^2 + (f x+δ/2-P.E)^2 / P.U^2)/2 ≤ P.lam * D^2/2 + 2)
    (hc : ConvexOn ℝ Set.univ f)
    (hs : ∀ q b, f q + ⟪G q,b-q⟫ ≤ f b)
    (hupper : ∀ q a, f (q+a) ≤ f q + ⟪G q,a⟫ + P.L/2*‖a‖^2) :
    f (loop (oracle f G) (cutoffSteps n K) (beginRun P)).y - f x ≤ δ := by
  let R := loop (oracle f G) (cutoffSteps n K) (beginRun P)
  have hv : Good (beginRun P) f x δ := by
    refine ⟨?_,init_valid P.hl P.hu P.ha _ _ _⟩
    change f P.o ≤ P.E-P.A
    linarith only [he]
  have hv' : Good R f x δ := loop_good hδ hL hc hs hupper _ _ hv
  have ht : R.t = cutoffSteps n K := (loop_cost _ _ _ (show (0:ℝ) ≤ 0 from le_rfl)).1
  have hh := hv'.2
  rw [ht] at hh
  have hbound := ceiling P.o x (f x) P.hl P.hu P.ha hh R.shape.row R.shape.cap
    hd hδ hL hn hK hu hK2 ha hl hq
  change f R.y - f x ≤ δ
  linarith only [hv'.1,hbound]

end Feasibility.Efficient.Lift
