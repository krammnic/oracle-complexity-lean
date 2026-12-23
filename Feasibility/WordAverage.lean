import Feasibility.WordLower

/-!
# Positive call count and the per-call lower bound

Until the first call the run is independent of the oracle. At high
precision two disjoint allowed balls rule out a correct output at that
stage. The same hard execution hence has a well-defined average cost.
-/
noncomputable section
namespace Feasibility.Survivors
open BlockWitness FixedReplay Real
variable {n : ℕ} {S : Type*} {step : S → Action (Vec n) S} {start : S}
  {k : ℕ} {O : Table (Vec n)} {ℓ : ℝ}

theorem run_before_call (h : (run step O start k).2.2 = 0) (U : Table (Vec n)) :
    run step U start k = run step O start k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run,Nat.add_eq_zero_iff] at h
    rw [run,run,ih h.1]
    have hz := h.2
    cases he : step (run step O start k).1 <;> simp [advance,he] at hz ⊢

theorem positive_calls (hn : 0 < n) (hl : 4 ≤ ℓ)
    (hc : Correct step start (Allowed n ℓ) (exp (-ℓ))) {w : Vec n}
    (hw : step (run step O start k).1 = .output w) :
    0 < (run step O start k).2.2 := by
  by_contra! hz
  have he : exp (-ℓ) < 1/4 := by
    rw [Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (exp_pos ℓ) (by norm_num)).mpr (by linarith [add_one_le_exp ℓ])
  have near (z : Vec n) (hs : ‖z‖ ≤ 1/2) : ‖w-z‖ ≤ exp (-ℓ) := by
    have ha : Allowed n ℓ z := by
      intro x hx i
      rw [← Real.norm_eq_abs]
      apply (PiLp.norm_apply_le x i).trans
      change ‖x-z‖ ≤ exp (-ℓ) at hx
      linarith only [norm_sub_norm_le x z,hx,hs,he]
    have hv := complete_valid (T := fun _ : Vec n => none) (exp_pos (-ℓ)).le
      (by simp [Compatible]) (Set.mem_univ z)
    have hc' := hc z ha _ hv k
    rw [run_before_call (Nat.eq_zero_of_le_zero hz), hw] at hc'
    exact hc'
  let v : Vec n := EuclideanSpace.single ⟨0,hn⟩ (1/2)
  have hv : ‖v‖ = 1/2 := by
    unfold v; rw [EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  have h₀ := near 0 (by simp)
  rw [sub_zero] at h₀
  have h₁ := near v hv.le
  rw [norm_sub_rev] at h₁
  linarith only [h₀,h₁,hv,he,norm_sub_norm_le v w]

namespace Trial.WordMachine
variable {a b m D : ℕ} {K H ι : Type} {A : ℝ}
  (M : WordMachine n a b K H ι) (lib : ι → Gate.Graph (Fin a) m D)
  [Fintype ι] {start : State K H}

theorem average (ha : 3 ≤ a) (hm : 2 ≤ m) (hD : 2 ≤ D)
    (hs : M.Recognized lib) (hA : 0 < A)
    (hn : threshold (budget (cost ι a b m D)) A ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hc : Correct M.step start (Allowed n ℓ) (exp (-ℓ)))
    (ht : Terminates M.step start (Allowed n ℓ) (exp (-ℓ)))
    (hq : Cap M.step start A ℓ) :
    ∃ (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      Allowed n ℓ z ∧ Valid O z (exp (-ℓ)) ∧
      M.step (run M.step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-ℓ) ∧
      0 < (run M.step O start k).2.2 ∧
      alpha (cost ι a b m D)/65536 * (n:ℝ)^3 * log (n / exp (-ℓ)) ≤
        ((run M.step O start k).2.1:ℝ) ∧
      alpha (cost ι a b m D)/(65536*A) * (n:ℝ)^2 ≤
        ((run M.step O start k).2.1:ℝ) / (run M.step O start k).2.2 := by
  obtain ⟨z,O,k,w,hz,ho,hw,hnear,ht',ha'⟩ := M.cubic lib ha hm hD hs hA hn hl hc ht hq
  have h : 192 ≤ n :=
    threshold_large (C := budget (cost ι a b m D)) (circuitBudget_pos _) hn
  have hℓ : 4 ≤ ℓ := (show (4:ℝ) ≤ n by exact_mod_cast (show 4 ≤ n by omega)).trans hl
  have hp := positive_calls (by omega) hℓ hc hw
  exact ⟨z,O,k,w,hz,ho,hw,hnear,hp,ht',(le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr ha'⟩

end Trial.WordMachine
end Feasibility.Survivors
