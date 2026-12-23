import Feasibility.QueryTheorem
import Feasibility.MeasureLip
import Feasibility.MeasureSmooth
import Feasibility.MeasureLipInputs
import Feasibility.MeasurePolicy

/-! # The five full-domain guarantees with measurable decision rules

The same legal tree is used on every input. Its finite-history actions are
measurable, and so is evaluation on every jointly measurable family of
reply maps. The numerical class parameters are fixed throughout.
-/
noncomputable section
namespace Feasibility.MeasurableQuery
open Free Profile Reductions Query
variable {n : ℕ} {D G L μ δ r : ℝ}

section
variable {X A Y : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y]
    [Inhabited X] [Inhabited A] {allowed : X → Prop} {g : (X → A) → Y × ℕ}

def Strategy (allowed : X → Prop) (g : (X → A) → Y × ℕ) : Prop :=
  ∃ p : Plan allowed A Y, Plan.Joint (fun _ : Unit => p) ∧ Measurable p.action ∧
    (∀ F, p.eval F = g F) ∧
    ∀ {I : Type} [MeasurableSpace I] (F : I → X → A),
      Measurable (fun z : I × X => F z.1 z.2) → Measurable (fun i => g (F i))

theorem certify (hg : Adaptive allowed (fun _ : Unit => g)) : Strategy allowed g := by
  obtain ⟨p,hp,he⟩ := hg.plan
  refine ⟨p,hp, hp.action.comp ((measurable_const (a := ())).prodMk measurable_id),he,?_⟩
  intro I _ F hF
  exact hg.measurable_eval (measurable_const (a := ())) hF

end

theorem separation (hn : 0 < n) (hr : 0 < r) (D : ℝ) :
    ∃ algorithm : (Space n → Option (Space n)) → Option (Space n) × ℕ,
    Access (fun _ => True) algorithm ∧
    Strategy (fun _ => True) algorithm ∧
    ∀ S O, valid S O →
      let p := algorithm O
      ((∃ u, p.1 = some u ∧ u ∈ S) ∨
       (p.1 = none ∧ ¬ ∃ z, ‖z‖ ≤ D ∧ ∀ u, ‖u-z‖ ≤ r → u ∈ S)) ∧
      1 + (p.2:ℝ) ≤ upper * (1 + cost n (D^2/r^2)) := by
  refine ⟨_,separation_access 0 D r,
    certify (separation_adaptive 0 D r),?_⟩
  intro S O hO
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Free.separation hO 0 D (by rwa [Fintype.card_fin]) hr
  simp only [sub_zero,Fintype.card_fin] at h
  exact ⟨h.1,uniform hp (by positivity) (a:=factor) (by linarith [factor_pos]) h.2⟩

theorem lipschitz (hn : 0 < n) (D : ℝ) (hG : 0 ≤ G) (hδ : 0 < δ) :
    ∃ algorithm : Solver n, Access (fun q => ‖q‖ ≤ D) algorithm ∧
    Strategy (fun q => ‖q‖ ≤ D) algorithm ∧
    ∀ f F y, exactOracle f D F → Regular f G D → ‖y‖ ≤ D →
      let p := algorithm F
      ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧
      1 + (p.2:ℝ) ≤ upper * (1 + cost n ((G*D/δ)^2)) := by
  refine ⟨_,ordinary_access D G δ,
    certify (ordinary_adaptive D G δ),?_⟩
  intro f F y hF hf hy
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Free.lipschitz hF hf hy (by rwa [Fintype.card_fin]) hG hδ
  rw [Fintype.card_fin] at h
  exact ⟨h.1,h.2.1,uniform hp (sq_nonneg _) (a:=4*factor) (by linarith [factor_pos]) h.2.2⟩

theorem lipschitz_strong (hn : 0 < n) (hμ : 0 < μ) (hD : 0 < D) (hd : μ*D ≤ G/2)
    (hδ : 0 < δ) :
    ∃ algorithm : Solver n, Access (fun q => ‖q‖ ≤ D) algorithm ∧
    Strategy (fun q => ‖q‖ ≤ D) algorithm ∧
    ∀ f F y, exactOracle f D F → Regular f G D → ‖y‖ ≤ D →
      ConvexOn ℝ {u | ‖u‖ ≤ D} (fun u => f u - μ/2 * ‖u‖^2) →
      (∀ u, ‖u‖ ≤ D → f y ≤ f u) →
      let p := algorithm F
      ‖p.1‖ ≤ D ∧ f p.1 - f y ≤ δ ∧
      1 + (p.2:ℝ) ≤ upper * (1 + cost n (min ((G*D/δ)^2) (G^2/(μ*δ)))) := by
  refine ⟨_,Free.strong_access D G μ δ,
    certify (Free.strong_adaptive D G μ δ),?_⟩
  intro f F y hF hf hy hc hm
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hG : 0 < G := by linarith [mul_pos hμ hD]
  have h := Free.strong_lipschitz hF hf hy hc hm hμ hG hd hδ (by rwa [Fintype.card_fin])
  dsimp only at h ⊢
  rw [Fintype.card_fin] at h ⊢
  exact ⟨h.1,h.2.1,uniform hp (le_min (sq_nonneg _) (by positivity)) le_rfl h.2.2⟩

theorem smooth (hn : 0 < n) (o : Space n) (hD : 0 ≤ D) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ algorithm : Solver n, Access (fun _ => True) algorithm ∧
    Strategy (fun _ => True) algorithm ∧
    ∀ (f : Space n → ℝ) (g : Space n → Space n) (x : Space n),
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) → ConvexOn ℝ Set.univ f →
      (∀ z y, ‖g z - g y‖ ≤ L*‖z-y‖) → (∀ z, f x ≤ f z) → ‖o-x‖ ≤ D →
      let p := algorithm (Lift.oracle f g)
      f p.1 - f x ≤ δ ∧ 1 + (p.2:ℝ) ≤ upper * (1+cost n (D*Real.sqrt (L/δ))) := by
  refine ⟨_,Lift.plain_access o D L δ,
    certify (Lift.plain_adaptive (o := fun _ : Unit => o) measurable_const D L δ),?_⟩
  intro f g x hf hc hg hm hd
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Lift.smooth hf hc hg (by rw [Fintype.card_fin]; exact_mod_cast hn) hL hδ hm o hd
  rw [Fintype.card_fin] at h
  exact ⟨h.1,uniform hp (by positivity) (a:=factor+1) (by norm_num [factor,C,gain]) h.2⟩

theorem smooth_strong (hn : 0 < n) (o : Space n) (hD : 0 ≤ D) (hμ : 0 < μ)
    (hr : 2 ≤ L/μ) (hδ : 0 < δ) :
    ∃ algorithm : Solver n, Access (fun _ => True) algorithm ∧
    Strategy (fun _ => True) algorithm ∧
    ∀ (f : Space n → ℝ) (g : Space n → Space n) (x : Space n),
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) →
      ConvexOn ℝ Set.univ (fun z => f z - μ/2 * ‖z‖^2) →
      (∀ z y, ‖g z - g y‖ ≤ L*‖z-y‖) → (∀ z, f x ≤ f z) → ‖o-x‖ ≤ D →
      let p := algorithm (Lift.oracle f g)
      let b := min (n:ℝ) (Real.sqrt (L/μ))
      f p.1 - f x ≤ δ ∧ 1 + (p.2:ℝ) ≤ upper * (1+cost b (D*Real.sqrt (L/δ))) := by
  refine ⟨_,Lift.strong_access o D L μ δ,
    certify (Lift.strong_adaptive (o := fun _ : Unit => o) measurable_const D L μ δ),?_⟩
  intro f g x hf hc hg hm hd
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < L := by linarith [(le_div_iff₀ hμ).mp hr]
  have h := Lift.strong_smooth hf hc hg (by rw [Fintype.card_fin]; exact_mod_cast hn)
    hl hμ (by linarith) hδ hm o hd
  rw [Fintype.card_fin] at h
  exact ⟨h.1,uniform (lt_min hp (by positivity)) (by positivity) (a:=factor+1)
    (by norm_num [factor,C,gain]) h.2⟩

end Feasibility.MeasurableQuery
