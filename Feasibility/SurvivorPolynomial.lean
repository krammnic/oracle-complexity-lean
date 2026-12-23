import Feasibility.BlockPolynomial

/-!
# High precision with a bounded family of polynomial equations

The code-independent constants depend on a single bound C on the sizes
of local descriptions. Termination, correctness, and a path realization
are separate hypotheses. No measure, grid, or growth-rate assumptions
are supplied to these theorems.
-/
noncomputable section
namespace Feasibility.Survivors
open FixedReplay Real BlockWitness BlockWitness.Cube
variable {d n r h p c B D C L : ℕ} {ℓ A : ℝ}
  {S : Type*} {step : S → Action (Vec n) S} {start : S}

def coefficient (C : ℕ) := rate (allowance C)
def threshold (C : ℕ) (A : ℝ) := max (cutoff (allowance C)) (65536*A / coefficient C)

theorem coefficient_pos (hC : 0 < C) : 0 < coefficient C :=
  rate_pos (allowance_one hC)

theorem threshold_large (hC : 0 < C) (hn : threshold C A ≤ n) : 192 ≤ n := by
  have hA := allowance_one hC
  have ht := (max_le_iff.mp hn).1
  have h : (192:ℝ) ≤ n := by
    linarith only [cutoff_le hA,ht,one_le_pow₀ hA (n:=2)]
  exact_mod_cast h

def RequestGood (step : S → Action (Vec n) S) (r d C : ℕ) (ℓ : ℝ)
    (u : MatrixDraw d) :=
  OneCut step (padded n (matrix u)) centroid (exp (-ℓ)) ℓ r (calls d ℓ (coefficient C))

def Cap (step : S → Action (Vec n) S) (start : S) (A ℓ : ℝ) :=
  ∀ z, Allowed n ℓ z → ∀ O, Valid O z (exp (-ℓ)) → ∀ k w,
    step (run step O start k).1 = .output w →
    ((run step O start k).2.2:ℝ) ≤ A * n * log (n / exp (-ℓ))

/-- The joint charge requires no query budget. -/
theorem polynomial_joint (s : System d (r+1) h p c B D) (hC : 0 < C)
    (hn : cutoff (allowance C) ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hr : r+1 = n/4) (hd : d = 2*(r+1))
    (hsize : Bounds s C L (calls d ℓ (coefficient C)) ℓ)
    (hp : Paths s L ℓ (RequestGood step (r+1) d C ℓ))
    (hs : Correct step start (Allowed n ℓ) (exp (-ℓ)))
    (ht : Terminates step start (Allowed n ℓ) (exp (-ℓ))) :
    ∃ (u : MatrixDraw d) (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      z ∈ padded n (matrix u) '' cube d ∧ Allowed n ℓ z ∧ Valid O z (exp (-ℓ)) ∧
      step (run step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-ℓ) ∧
      coefficient C/32768 * (n:ℝ)^3 * log (n / exp (-ℓ)) ≤
        ((run step O start k).2.1:ℝ) + (n:ℝ)*(run step O start k).2.2 := by
  obtain ⟨F⟩ := polynomial_inputs s hC hn hl hr hd hsize hp
  have hn' : 192 ≤ n := threshold_large (A := 0) hC (max_le hn (by simp))
  exact cubic_joint hn' hl (coefficient_pos hC) (rate_size (allowance_one hC) hn)
    hr (Cube.small F.pos) F.toInputs hs ht

/-- Both scalar lower bounds hold on the same fixed oracle. -/
theorem polynomial_cubic (s : System d (r+1) h p c B D) (hC : 0 < C)
    (ha : 0 < A) (hn : threshold C A ≤ n) (hl : (n:ℝ) ≤ ℓ)
    (hr : r+1 = n/4) (hd : d = 2*(r+1))
    (hsize : Bounds s C L (calls d ℓ (coefficient C)) ℓ)
    (hp : Paths s L ℓ (RequestGood step (r+1) d C ℓ))
    (hs : Correct step start (Allowed n ℓ) (exp (-ℓ)))
    (ht : Terminates step start (Allowed n ℓ) (exp (-ℓ))) (hq : Cap step start A ℓ) :
    ∃ (u : MatrixDraw d) (z : Vec n) (O : Table (Vec n)) (k : ℕ) (w : Vec n),
      z ∈ padded n (matrix u) '' cube d ∧ Allowed n ℓ z ∧ Valid O z (exp (-ℓ)) ∧
      step (run step O start k).1 = .output w ∧ ‖w-z‖ ≤ exp (-ℓ) ∧
      coefficient C/65536 * (n:ℝ)^3 * log (n / exp (-ℓ)) ≤ ((run step O start k).2.1:ℝ) ∧
      coefficient C/(65536*A) * (n:ℝ)^2 * (run step O start k).2.2 ≤
        ((run step O start k).2.1:ℝ) := by
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨F⟩ := polynomial_inputs s hC hn₁ hl hr hd hsize hp
  have hb : 4*A ≤ coefficient C/16384 * n := by
    linarith only [(div_le_iff₀ (coefficient_pos hC)).mp hn₂]
  exact graph_cubic (threshold_large hC hn) hl (coefficient_pos hC) ha
    (rate_size (allowance_one hC) hn₁) hb hr (Cube.small F.pos) F.toInputs hs ht hq

end Feasibility.Survivors
