import Feasibility.GridGeneric

/-!
# A uniform projected grid bound for regular real zeros

Any finite family of B polynomial systems of degree at most D in v
variables, with v-k equations, can be perturbed to a sequence of fibers
with at most B (3(2D+1))^v ⌈5/ρ⌉^k projected cells per stage. Each regular
zero of any system is approximated from some stage onwards. Singular zeros
are allowed and need not have the expected dimension.
-/
noncomputable section
namespace Feasibility.Grid
open Set Filter Topology
variable {I J O : Type} [Fintype I] [Fintype J] {D k B : ℕ} {ρ : ℝ}

theorem interval_exists (hρ : 0 < ρ) (u : ℝ) (hu : |u| ≤ 2) :
    ∃ j : Fin ⌈5/ρ⌉₊, u ∈ Icc (lo ρ j) (hi ρ j) := by
  let t := (u+2)/ρ
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  have ht : 0 ≤ t := div_nonneg (by linarith) hρ.le
  have hlt : t < 5/ρ := (div_lt_div_of_pos_right (by linarith : u+2 < 5) hρ)
  refine ⟨⟨⌊t⌋₊,Nat.lt_ceil.mpr ((Nat.floor_le ht).trans_lt hlt)⟩,?_⟩
  have l := (le_div_iff₀ hρ).mp (Nat.floor_le ht)
  have h := (div_lt_iff₀ hρ).mp (Nat.lt_floor_add_one t)
  simp only [mem_Icc,hi,lo]
  constructor <;> linarith

/-- One perturbed fiber. The projected coordinates can be any subset. -/
theorem cover {F : (I → ℝ) → J → ℝ} {y : J → ℝ}
    (hF : ∀ j, Poly D (fun x => F x j)) (hρ : 0 < ρ) (e : O → I)
    (hs : Sparse F ρ ⌈5/ρ⌉₊ k y) :
    ∃ g : Fin ((3*(2*D+1))^Fintype.card I * ⌈5/ρ⌉₊^k) → O → ℝ,
    ∀ x, F x = y → (∀ i, |x (e i)| ≤ 2) → ∃ j, ∀ i, |x (e i) - g j i| ≤ ρ := by
  classical
  let L := ⌈5/ρ⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  let A := occupied (range e) ρ L F y
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin ((3*(2*D+1))^Fintype.card I * L^k)) by
      rw [Fintype.card_fin]; exact cell_count hF hρ hL hs _)
  let g (u : A) (i : O) := lo ρ (u.val (e i))
  refine ⟨Function.extend b g 0, fun x hx h => ?_⟩
  have hf (i : I) : ∃ j : Fin L, (i ∉ range e → j.val = 0) ∧
      (i ∈ range e → x i ∈ Icc (lo ρ j) (hi ρ j)) := by
    by_cases hi' : i ∈ range e
    · obtain ⟨a,rfl⟩ := hi'
      obtain ⟨j,hj⟩ := interval_exists hρ _ (h a)
      exact ⟨j,fun hn => (hn (mem_range_self _)).elim,fun _ => hj⟩
    · exact ⟨⟨0,hL⟩,fun _ => rfl,fun hv => (hi' hv).elim⟩
  choose c hc hmem using hf
  let u : A := ⟨c,hc,x,hmem,hx⟩
  refine ⟨b u,fun i => ?_⟩
  rw [b.injective.extend_apply g 0]
  change |x (e i) - lo ρ (c (e i))| ≤ ρ
  obtain ⟨h₁,h₂⟩ := hmem (e i) (mem_range_self i)
  unfold hi at h₂
  rw [abs_le]
  constructor <;> linarith

/-- A common grid for all descriptions, including all possible advice
values in the hidden coordinates. No input sign-count bound is needed. -/
theorem uniform (F : Fin B → (I → ℝ) → J → ℝ) (e : O → I)
    (hF : ∀ b j, Poly D (fun x => F b x j))
    (hdim : Fintype.card I = Fintype.card J + k) (hρ : 0 < ρ) :
    ∃ (fiber : ℕ → Set (O → ℝ))
      (g : ℕ → Fin (B*(3*(2*D+1))^Fintype.card I*⌈5/ρ⌉₊^k) → O → ℝ),
    (∀ b x, Regular (F b) x → ∀ᶠ n in atTop,
      ∃ z ∈ fiber n, ∀ i, |x (e i) - z i| ≤ ρ) ∧
    (∀ n z, z ∈ fiber n → (∀ i, |z i| ≤ 2) → ∃ j, ∀ i, |z i - g n j i| ≤ ρ) := by
  classical
  choose y hy hlim using fun b => perturb (hF b) hdim ρ ⌈5/ρ⌉₊
  choose g hg using fun n b => cover (hF b) hρ e (hy b n)
  let A := (3*(2*D+1))^Fintype.card I*⌈5/ρ⌉₊^k
  let m : Fin B × Fin A ≃ Fin (B*(3*(2*D+1))^Fintype.card I*⌈5/ρ⌉₊^k) :=
    Fintype.equivOfCardEq (by simp [A,mul_assoc])
  let S (n : ℕ) := {z : O → ℝ | ∃ b x, F b x = y b n ∧ z = x ∘ e}
  refine ⟨S, fun n j => g n (m.symm j).1 (m.symm j).2, ?_,?_⟩
  · intro b x hx
    filter_upwards [approx (hF b) hx (hlim b) hρ] with n hn
    obtain ⟨w,hw,hw'⟩ := hn
    exact ⟨w ∘ e,⟨b,w,hw,rfl⟩,fun i => hw' (e i)⟩
  · rintro n _ ⟨b,x,hx,rfl⟩ hz
    obtain ⟨j,hj⟩ := hg n b x hx hz
    exact ⟨m (b,j),by simpa only [Equiv.symm_apply_apply] using hj⟩

end Feasibility.Grid
