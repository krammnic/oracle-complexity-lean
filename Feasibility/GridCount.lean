import Feasibility.GridFaces

/-!
# Counting occupied projected cells of a sparse fiber

A cell is classified by its active sides and the addresses of only its
active coordinates. Within each class its minimum determines the cell.
The same separated-power equations hold for all minima of this class.
-/
noncomputable section
namespace Feasibility.Grid
open Set Filter Topology
variable {I J : Type} [Fintype I] [Fintype J] {L D k : ℕ}
  {F : (I → ℝ) → J → ℝ} {y : J → ℝ} {V : Set I} {ρ : ℝ}

def occupied (V : Set I) (ρ : ℝ) (L : ℕ) (F : (I → ℝ) → J → ℝ) (y : J → ℝ) :=
  {c : I → Fin L | (∀ i ∉ V, (c i).val = 0) ∧ ∃ x ∈ cell V ρ c, F x = y}

theorem interval_unique (hρ : 0 < ρ) {a b : Fin L} {w : ℝ}
    (h₁ : w ∈ Ioo (lo ρ a) (hi ρ a)) (h₂ : w ∈ Ioo (lo ρ b) (hi ρ b)) :
    a = b := by
  have hn (i j : Fin L) (h : i < j) : hi ρ i ≤ lo ρ j := by
    have h' : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    unfold hi lo
    linarith only [mul_le_mul_of_nonneg_right h' hρ.le]
  exact le_antisymm (le_of_not_gt fun h => (not_lt_of_ge (hn _ _ h)) (h₁.1.trans h₂.2))
    (le_of_not_gt fun h => (not_lt_of_ge (hn _ _ h)) (h₂.1.trans h₁.2))

open Classical in
theorem compress (hL : 0 < L) (k : ℕ) :
    ∃ decode : (I → Option Bool) → (Fin k → Fin L) → I → Fin L,
    ∀ (a : I → Option Bool) (c : I → Fin L), Fintype.card (fixed a) ≤ k →
      ∃ r : Fin k → Fin L, ∀ i ∈ fixed a, decode a r i = c i := by
  let zero : Fin L := ⟨0,hL⟩
  have emb (a : I → Option Bool) (h : Fintype.card (fixed a) ≤ k) :
      Nonempty (fixed a ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let e (a : I → Option Bool) (h : Fintype.card (fixed a) ≤ k) := (emb a h).some
  refine ⟨fun a r i => if h : Fintype.card (fixed a) ≤ k then
      if hi : i ∈ fixed a then r (e a h ⟨i,hi⟩) else zero else zero, ?_⟩
  intro a c h
  let g : fixed a → Fin L := fun i => c i.val
  refine ⟨Function.extend (e a h) g (fun _ => zero), ?_⟩
  intro i hi
  simp only [dif_pos h,dif_pos hi]
  exact (e a h).injective.extend_apply g (fun _ => zero) ⟨i,hi⟩

theorem grouped {A W : Type} [Fintype A] [Fintype W] (p : ℕ)
    (b : A → W) (X : A → I → ℝ)
    (hinj : ∀ u v, b u = b v → X u = X v → u = v)
    (he : ∀ w i, ∃ k f, k < p ∧ Poly k f ∧ ∀ u, b u = w →
        X u i ^ p = f (X u)) :
    Fintype.card A ≤ p ^ Fintype.card I * Fintype.card W := by
  classical
  rw [← Finset.card_univ (α:=A), ← Finset.card_univ (α:=W)]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=b) (fun _ _ => Finset.mem_univ _) _
  intro w _
  let S := Finset.univ.filter (fun u => b u = w)
  have h (u : ↥S) : b u.val = w := (Finset.mem_filter.mp u.property).2
  rw [← Fintype.card_coe]
  apply root_bound (fun u : ↥S => X u.val)
  · exact fun u v e => Subtype.ext (hinj _ _ ((h u).trans (h v).symm) e)
  · intro i
    obtain ⟨k,f,hk,hf,hh⟩ := he w i
    exact ⟨_,_,hk,hf,fun u => hh _ (h u)⟩

open Classical in
theorem cell_count (hF : ∀ j, Poly D (fun x => F x j)) (hρ : 0 < ρ)
    (hL : 0 < L) (hs : Sparse F ρ L k y) (V : Set I) :
    Fintype.card (occupied V ρ L F y) ≤ (3*(2*D+1))^Fintype.card I * L^k := by
  let A := occupied V ρ L F y
  have hall := (eventually_all.mpr (fun c : A => minimize hF hs c.property.2)).exists
  obtain ⟨t,ht⟩ := hall
  choose X hX hx hmin using ht
  let a (u : A) := tag V ρ u.val (X u)
  obtain ⟨decode,hdecode⟩ := compress (I:=I) hL k
  choose r hr using (fun u : A => hdecode (a u) u.val (hx u))
  let b (u : A) := (a u,r u)
  have hinj (u v : A) (he : b u = b v) (h : X u = X v) : u = v := by
    have ha : a u = a v := congrArg Prod.fst he
    have hb : r u = r v := congrArg Prod.snd he
    apply Subtype.ext
    funext i
    by_cases hm : i ∈ V
    · by_cases hn : a u i = none
      · have hh := tag_interior (hX u) i hm hn
        rw [h] at hh
        exact interval_unique hρ hh (tag_interior (hX v) i hm ((congrFun ha i).symm.trans hn))
      · have hi : i ∈ fixed (a u) := hn
        have hr' := hr u i hi
        rw [ha,hb] at hr'
        exact hr'.symm.trans (hr v i (ha ▸ hi))
    · exact Fin.ext ((u.property.1 i hm).trans (v.property.1 i hm).symm)
  have hw : Fintype.card ((I → Option Bool) × (Fin k → Fin L)) =
      3^Fintype.card I * L^k := by simp [Fintype.card_fun]
  rw [mul_pow,mul_comm (3^_),mul_assoc,← hw]
  apply grouped _ b X hinj
  rintro ⟨a',r'⟩ i
  by_cases hn : a' i = none
  · obtain ⟨g,hg,he⟩ := stationary hF y t i
    refine ⟨_,_,Nat.lt_succ_self _,hg,fun u hu => he _ (hmin u i ?_)⟩
    have ha : a u = a' := congrArg Prod.fst hu
    exact (congrFun ha i).trans hn
  · refine ⟨_,_,by omega,Poly.const ((target ρ (decode a' r') a' i)^(2*D+1)),?_⟩
    intro u hu
    have ha : a' = a u := (congrArg Prod.fst hu).symm
    have hb : r' = r u := (congrArg Prod.snd hu).symm
    subst a' r'
    have hi : i ∈ fixed (a u) := hn
    have ht' : X u i = target ρ u.val (a u) i := tag_face V ρ u.val (X u) i hi
    rw [ht']
    simp only [target,hr u i hi]

end Feasibility.Grid
