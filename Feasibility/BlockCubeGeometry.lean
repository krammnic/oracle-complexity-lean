import Feasibility.BlockCubePadding

/-!
# Bounds for the three trial cut types

The estimates use arbitrary errors in the prescribed small ball. No
probability convention is needed on the error or on the replay path.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Real FixedReplay BlockWitness MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ} {T : Mat d} {ℓ : ℝ} {P : Set (Space d)} {e v b : Vec d}

def axis (i : Fin d) (s : Bool) : Vec d :=
  if s then EuclideanSpace.single i 1 else -EuclideanSpace.single i 1

theorem axis_norm (i : Fin d) (s : Bool) : ‖axis i s‖ = 1 := by
  cases s <;> simp [axis,EuclideanSpace.norm_single]

theorem axis_value (i : Fin d) (s : Bool) (x : Vec d) :
    ⟪axis i s,x⟫ = if s then x i else -x i := by
  cases s
  · exact (inner_neg_left _ _).trans (congrArg Neg.neg (single x i))
  · exact single x i

theorem on_cube {z : Space d} (hz : z ∈ cube d) (i : Fin d) : |z i| ≤ 1/4 :=
  abs_le.mpr ⟨by have h : -1/4 ≤ z i := hz.1 i; linarith,hz.2 i⟩

theorem axis_cube {z : Space d} (hz : z ∈ cube d) (i : Fin d) (s : Bool) :
    ⟪axis i s,vec z⟫ ≤ 1/4 := by
  rw [axis_value]
  change (if s then z i else -z i) ≤ 1/4
  split
  · exact (le_abs_self _).trans (on_cube hz i)
  · exact (neg_le_abs _).trans (on_cube hz i)

theorem centroid_mem (hp : P ⊆ cube d) (hk : IsCompact P) (hv : Convex ℝ P)
    (hm : 0 < volume.real P) : centroid P ∈ cube d := by
  have dead (i : Fin d) (s : Bool) : ⟪axis i s,vec (centroid P)⟫ ≤ 1/4 := by
    let a := (WithLp.equiv 2 _ : Vec d ≃ Space d) (axis i s)
    have h := central_depth d P hp hk hv hm a
    obtain ⟨x,hx,hf⟩ := nonempty_of_measureReal_ne_zero
      ((show 0 < volume.real P/3 by positivity).trans_le h).ne'
    have hh : ⟪axis i s,vec (centroid P)⟫ ≤ ⟪axis i s,vec x⟫ := by
      change ⟪vec a,vec (centroid P)⟫ ≤ ⟪vec a,vec x⟫
      rw [inner_vec,inner_vec]
      exact hf
    exact hh.trans (axis_cube (hp hx) i s)
  constructor
  · intro i
    have h := dead i false
    rw [axis_value] at h
    change -(centroid P i) ≤ 1/4 at h
    change -1/4 ≤ centroid P i
    linarith
  · intro i
    have h := dead i true
    rw [axis_value] at h
    exact h

theorem norm_box (hd : 0 < d) {x : Vec d} {r : ℝ}
    (hr : 0 ≤ r) (hx : ∀ i, |x i| ≤ r) : ‖x‖ ≤ d*r := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow]
  calc
    _ ≤ ∑ _i : Fin d, r^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hx i) _
    _ = (d:ℝ)*r^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [h]) (sq_nonneg _)

def bounded (x : Vec d) := ∀ i, |x i| ≤ 1

theorem box_norm (hd : 0 < d) (hb : bounded b) : ‖b‖ ≤ d := by
  simpa using norm_box hd zero_le_one hb

theorem image_axis (hd : 0 < d) (ht : SmallMatrix T) (i : Fin d) (s : Bool) :
    ‖T (axis i s)‖ ≤ 1 := by
  have h : ‖T (EuclideanSpace.single i 1)‖ ≤ 1 :=
    (norm_box hd (by positivity) (ht i)).trans_eq (mul_one_div_cancel (by positivity))
  cases s <;> simpa [axis] using h

theorem image_bounded (hd : 0 < d) (ht : SmallMatrix T) (hb : bounded b) :
    bounded (T b) := by
  intro j
  have hs : T b j = ∑ i, b i * T (EuclideanSpace.single i 1) j := by
    rw [← single (T b) j]
    conv_lhs => arg 2; arg 2; rw [← decompose b]
    rw [map_sum,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,real_inner_smul_right,single]
  rw [hs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, 1 / (d:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb i)).trans (ht i j)
    _ = 1 := by simp [hd.ne']

def tau (ℓ : ℝ) := (delta ℓ)^3

theorem tau_eq (ℓ : ℝ) : tau ℓ = exp (-3*ℓ/4) := by
  rw [tau,delta,← exp_nat_mul]
  congr 1
  ring

theorem tau_pos (ℓ : ℝ) : 0 < tau ℓ := pow_pos (delta_pos _) _

theorem epsilon_eq (ℓ : ℝ) : exp (-ℓ) = tau ℓ * delta ℓ := by
  rw [tau_eq,delta,← exp_add]
  congr 1
  ring

structure Scale (d : ℕ) (ℓ : ℝ) : Prop where
  dim : 0 < d
  small : 160*(d:ℝ)*delta ℓ ≤ 1

theorem Scale.of_log (hd : 0 < d) (hl : 8 * (log d + 6) ≤ ℓ) : Scale d ℓ :=
  ⟨hd,small_delta hd hl⟩

theorem Scale.delta_le (H : Scale d ℓ) : delta ℓ ≤ 1/160 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast H.dim
  linarith only [H.small,mul_le_mul_of_nonneg_right hd (delta_pos ℓ).le]

theorem Scale.tau_le (H : Scale d ℓ) : tau ℓ ≤ 1 := by
  exact pow_le_one₀ (delta_pos _).le (by linarith only [H.delta_le])

theorem Scale.epsilon_le (H : Scale d ℓ) : exp (-ℓ) ≤ 1/4 := by
  rw [epsilon_eq]
  exact (mul_le_of_le_one_left (delta_pos _).le H.tau_le).trans (by linarith only [H.delta_le])

theorem Scale.gap (H : Scale d ℓ) : 8*d*exp (-ℓ) < tau ℓ := by
  rw [epsilon_eq]
  linarith only [mul_le_mul_of_nonneg_right H.small (tau_pos ℓ).le, tau_pos ℓ]

theorem Scale.main (H : Scale d ℓ) : 3*d*exp (-ℓ) < tau ℓ := by
  linarith only [H.gap,show 0 ≤ d*exp (-ℓ) by positivity]

theorem Scale.row (H : Scale d ℓ) : 2*exp (-ℓ) < tau ℓ/(4*d) :=
  (lt_div_iff₀ (by have := H.dim; positivity)).mpr (by linarith only [H.gap])

theorem err (hd : 0 < d) (he : ‖e‖ ≤ tau ℓ/(100*d)) :
    ‖e‖ * d ≤ tau ℓ/100 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  linarith only [(le_div_iff₀ (by positivity)).mp he]

theorem Scale.small_add (H : Scale d ℓ) (he : ‖e‖ ≤ tau ℓ/(100*d)) (hv : ‖v‖ ≤ delta ℓ) :
    ‖e‖ + ‖v‖ ≤ d := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast H.dim
  linarith only [hd,err H.dim he, H.tau_le, hv, H.delta_le,
    mul_le_mul_of_nonneg_left hd (norm_nonneg e)]

end Feasibility.Survivors.Trial
