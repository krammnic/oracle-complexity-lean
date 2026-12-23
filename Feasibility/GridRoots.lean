import Feasibility.BlockWitness

/-!
# Bounding the roots of separated leading powers

For a system xᵢ^p = fᵢ(x) with every fᵢ of degree strictly below p,
every function on a finite set of solutions is a linear combination
of monomials with each exponent below p. No multiplicity or generic
position assumption is required.
-/
noncomputable section
namespace Feasibility.Grid
open Module Set

variable {I : Type}

/-- An elementary certificate of a polynomial degree upper bound.
The multiplication rule adds degrees, including for intermediate gates. -/
inductive Poly : ℕ → ((I → ℝ) → ℝ) → Prop
| const (c : ℝ) : Poly 0 (fun _ => c)
| var (i : I) : Poly 1 (fun x => x i)
| add {k : ℕ} {f g} : Poly k f → Poly k g → Poly k (fun x => f x + g x)
| mul {k l : ℕ} {f g} : Poly k f → Poly l g → Poly (k+l) (fun x => f x * g x)
| up {k l : ℕ} {f} : Poly k f → k ≤ l → Poly l f

variable {k l : ℕ} {f g : (I → ℝ) → ℝ}

theorem Poly.scale (hf : Poly k f) (a : ℝ) : Poly k (fun x => a * f x) := by
  simpa only [zero_add] using (Poly.const a).mul hf

theorem Poly.sub (hf : Poly k f) (hg : Poly k g) : Poly k (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Poly.sum {J : Type} (s : Finset J) {f : J → (I → ℝ) → ℝ}
    (h : ∀ j ∈ s, Poly k (f j)) : Poly k (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.const (I:=I) 0).up (Nat.zero_le k)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem Poly.prod {J : Type} (s : Finset J) {f : J → (I → ℝ) → ℝ}
    (h : ∀ j ∈ s, Poly k (f j)) : Poly (s.card*k) (fun x => ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.const (I:=I) 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_not_mem hi, Nat.succ_mul,
      Nat.add_comm (s.card*k)]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

variable [Fintype I] {A : Type} [Fintype A]

def weight (e : I → ℕ) := ∑ i, e i
def mono (e : I → ℕ) (x : I → ℝ) := ∏ i, (x i)^(e i)

theorem shift [DecidableEq I] (e : I → ℕ) (i : I) (p : ℕ) (x : I → ℝ) :
    mono (e + Pi.single i p) x = mono e x * x i ^ p ∧
    weight (e + Pi.single i p) = weight e + p := by
  simp only [mono,weight,Pi.add_apply,pow_add,Finset.prod_mul_distrib,Finset.sum_add_distrib]
  simp [Pi.single_apply, apply_ite (fun u => _ ^ u)]

omit [Fintype A] in
theorem Poly.expand (hf : Poly k f) (X : A → I → ℝ) (S : Submodule ℝ (A → ℝ))
    (e : I → ℕ) (h : ∀ u, weight u ≤ weight e + k → (fun a => mono u (X a)) ∈ S) :
    (fun a => mono e (X a) * f (X a)) ∈ S := by
  classical
  induction hf generalizing e S with
  | const c =>
    simpa only [Pi.smul_def, smul_eq_mul, mul_comm c] using
      S.smul_mem c (h e (by simp))
  | var i =>
    simpa only [(shift e i 1 _).1, pow_one] using h (e + Pi.single i 1) (shift e i 1 0).2.le
  | add _ _ ih jh =>
    simp only [mul_add]
    exact S.add_mem (ih S e h) (jh S e h)
  | @mul k l f g _ _ ih jh =>
    let T : Submodule ℝ (A → ℝ) := {
      carrier := {w | (fun a => w a * g (X a)) ∈ S}
      add_mem' := by
        intro v w hv hw
        simp only [mem_setOf_eq, Pi.add_apply, add_mul]
        exact S.add_mem hv hw
      zero_mem' := by simp; exact S.zero_mem
      smul_mem' := by
        intro c v hv
        simp only [mem_setOf_eq, Pi.smul_apply,smul_eq_mul,mul_assoc]
        exact S.smul_mem c hv }
    simp only [← mul_assoc]
    apply ih T e
    intro u hu
    apply jh S u
    intro v hv
    exact h v (by omega)
  | up _ _ ih => exact ih S e fun u hu => h u (by omega)

omit [Fintype A] in
/-- Reduction of high exponents at the given solutions. -/
theorem reduction (X : A → I → ℝ) (p : ℕ)
    (eqs : ∀ i, ∃ k f, k < p ∧ Poly k f ∧ ∀ a, (X a i)^p = f (X a))
    (S : Submodule ℝ (A → ℝ))
    (base : ∀ e : I → Fin p, (fun a => mono (fun i => e i) (X a)) ∈ S) (e : I → ℕ) :
    (fun a => mono e (X a)) ∈ S := by
  classical
  induction e using WellFounded.induction (measure (weight (I:=I))).wf with
  | h e ih =>
    by_cases he : ∀ i, e i < p
    · exact base (fun i => ⟨_,he i⟩)
    push_neg at he
    obtain ⟨i,hi⟩ := he
    let u := e - Pi.single i p
    have hu : u + Pi.single i p = e := by
      funext j
      simp only [u,Pi.add_apply,Pi.sub_apply]
      apply Nat.sub_add_cancel
      by_cases hj : j = i
      · subst j; simpa using hi
      · simp [hj]
    obtain ⟨k,f,hk,hf,heq⟩ := eqs i
    have wh := (shift u i p 0).2
    rw [hu] at wh
    have hh := hf.expand X S u (fun v hv => ih v (show weight v < weight e by omega))
    convert hh using 1
    ext a
    rw [← heq, ← (shift u i p _).1, hu]

omit [Fintype I] in
theorem interpolation [DecidableEq A] (X : A → I → ℝ) (hx : Function.Injective X)
    (a : A) : ∃ k f, Poly k f ∧ ∀ b, f (X b) = if b = a then (1:ℝ) else 0 := by
  classical
  have sep (b : A) : ∃ f, Poly 1 f ∧ f (X a) = 1 ∧ (b ≠ a → f (X b) = 0) := by
    by_cases h : b = a
    · exact ⟨_, (Poly.const 1).up (Nat.zero_le _), rfl, fun hn => (hn h).elim⟩
    have hh : ¬ ∀ i, X a i = X b i := fun he => h (hx (funext he)).symm
    push_neg at hh
    obtain ⟨i,hi⟩ := hh
    exact ⟨_, ((Poly.var i).sub ((Poly.const (X b i)).up (Nat.zero_le 1))).scale
      (X a i - X b i)⁻¹, inv_mul_cancel₀ (sub_ne_zero.mpr hi), fun _ => by simp⟩
  choose f hf ha hb using sep
  refine ⟨_,_,Poly.prod Finset.univ (f:=f) (fun i _ => hf i), ?_⟩
  intro b
  split
  · subst b; simp [ha]
  · rename_i h
    exact Finset.prod_eq_zero (Finset.mem_univ b) (hb b h)

theorem root_bound (X : A → I → ℝ) (hx : Function.Injective X) (p : ℕ)
    (eqs : ∀ i, ∃ k f, k < p ∧ Poly k f ∧ ∀ a, (X a i)^p = f (X a)) :
    Fintype.card A ≤ p ^ Fintype.card I := by
  classical
  let V := fun (e : I → Fin p) (a : A) => mono (fun i => e i) (X a)
  let S := Submodule.span ℝ (range V)
  have base : ∀ e, V e ∈ S := fun e => Submodule.subset_span (mem_range_self e)
  have hall : S = ⊤ := by
    refine top_unique ?_
    intro v _
    have one (a : A) : Pi.single a (v a) ∈ S := by
      obtain ⟨k,f,hf,h⟩ := interpolation X hx a
      have H := hf.expand X S 0 (fun e _ => reduction X p eqs S base e)
      convert S.smul_mem (v a) H using 1
      ext b
      simp [Pi.single_apply,mono,h,mul_ite]
    have hsum : ∑ a, Pi.single a (v a) = v := by
      ext b; simp [Finset.sum_apply,Pi.single_apply]
    exact hsum ▸ S.sum_mem (t:=Finset.univ) (f:=fun a => Pi.single a (v a)) (fun a _ => one a)
  have h := finrank_span_le_card (R:=ℝ) (range V)
  rw [show Submodule.span ℝ (range V) = ⊤ from hall, finrank_top,finrank_pi] at h
  refine h.trans ?_
  rw [Set.toFinset_card]
  simpa [Fintype.card_fun] using Fintype.card_range_le V

end Feasibility.Grid
