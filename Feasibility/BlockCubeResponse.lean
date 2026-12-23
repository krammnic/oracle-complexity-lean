import Feasibility.BlockCubeGeometry

/-!
# A finite menu of fresh replies and its replay guarantee

A fixed trial vector and error determine 4d+1 oriented halfspaces.
Every query admits a strictly rejecting choice. After the perturbation
all menu entries contain the required retained balls. The latter
conclusion is independent of how the replay selected its entries.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Real FixedReplay BlockWitness MeasureTheory
open scoped RealInnerProductSpace

variable {d n : ℕ} {T : Mat d} {ℓ : ℝ} {P : Set (Space d)} {e b : Vec d}
  {c z v : Space d}

abbrev Tag (d : ℕ) := Option (Bool × Fin d × Bool)

theorem tag_count (d : ℕ) : Fintype.card (Tag d) = 4*d+1 := by
  simp [Tag]
  ring

def cut (T : Mat d) (ℓ : ℝ) (b e Δ : Vec d) (c : Space d) :
    Tag d → Cut (Pair (Vec d))
  | none => mainCut (perturbed T b e Δ) (graph (rows T) (vec c)) (tau ℓ)
  | some (false,i,s) => ⟨pair (axis i s) 0,1/2⟩
  | some (true,i,s) => ⟨pair (-T (axis i s)) (axis i s),tau ℓ/(4*d)⟩

def response (h : 2*d ≤ n) (T : Mat d) (ℓ : ℝ) (b e Δ : Vec d) (c : Space d)
    (j : Tag d) := padCut h (cut T ℓ b e Δ c j)

theorem residual (T : Mat d) (b e c : Vec d) (w : Pair (Vec d)) :
    ⟪perturbed T b e 0,w - graph (rows T) c⟫ =
      ⟪e,w.1 - c⟫ + ⟪b,w.2 - rows T w.1⟫ := by
  rw [inner_sub_right,on_graph (transposed T),inner_zero_left,WithLp.prod_inner_apply]
  change ⟪-T b + e + 0,w.1⟫ + ⟪b,w.2⟫ - _ = _
  rw [inner_add_left,inner_zero_left,inner_add_left,inner_neg_left,transposed T b w.1,
    inner_sub_right,inner_sub_right]
  ring

theorem signed (i : Fin d) (x : Vec d) :
    ∃ s, ⟪axis i s,x⟫ = |x i| := by
  rcases le_total 0 (x i) with h | h
  · exact ⟨true, (axis_value i true x).trans (abs_of_nonneg h).symm⟩
  · exact ⟨false,(axis_value i false x).trans (abs_of_nonpos h).symm⟩

theorem trial_rejects (T : Mat d) (hd : 0 < d) (hc : c ∈ cube d)
    (hb : bounded b) (he : ‖e‖ ≤ tau ℓ/(100*d)) (w : Pair (Vec d)) :
    ∃ j, Reject (cut T ℓ b e 0 c j) w := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ht := tau_pos ℓ
  by_cases hx : ∀ i, |w.1 i| ≤ 1
  · by_cases hr : ∀ i, |(w.2 - rows T w.1) i| ≤ tau ℓ/(4*d)
    · refine ⟨none,main_reject ?_⟩
      rw [residual]
      have hw : ‖w.1 - vec c‖ ≤ (d:ℝ)*2 := by
        apply norm_box hd (by norm_num)
        intro i
        change |w.1 i - c i| ≤ 2
        linarith only [abs_sub (w.1 i) (c i),hx i,on_cube hc i]
      have hu := (le_abs_self _).trans (abs_real_inner_le_norm e (w.1-vec c))
      have hi : ⟪b,w.2-rows T w.1⟫ ≤ tau ℓ/4 := by
        rw [inner_eq]
        calc
          _ ≤ ∑ _i : Fin d, tau ℓ/(4*d) := by
            apply Finset.sum_le_sum
            intro i _
            apply (le_abs_self _).trans
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hb i)).trans (hr i)
          _ = _ := by simp; field_simp; ring
      linarith only [hu,hi,ht,err hd he,mul_le_mul_of_nonneg_left hw (norm_nonneg e)]
    · push_neg at hr
      obtain ⟨i,hi⟩ := hr
      obtain ⟨s,hs⟩ := signed i (w.2-rows T w.1)
      refine ⟨some (true,i,s),?_⟩
      change tau ℓ/(4*d) < ⟪-T (axis i s),w.1⟫ + ⟪axis i s,w.2⟫
      rw [inner_neg_left,transposed T (axis i s)]
      rw [inner_sub_right] at hs
      linarith only [hi,hs]
  · push_neg at hx
    obtain ⟨i,hi⟩ := hx
    obtain ⟨s,hs⟩ := signed i w.1
    refine ⟨some (false,i,s),?_⟩
    change 1/2 < ⟪axis i s,w.1⟫ + ⟪(0:Vec d),w.2⟫
    rw [inner_zero_left,hs]
    linarith only [hi]

theorem rejects (h : 2*d ≤ n) (T : Mat d) (hd : 0 < d) (hc : c ∈ cube d)
    (hb : bounded b) (he : ‖e‖ ≤ tau ℓ/(100*d)) (w : Vec n) :
    ∃ j, Reject (response h T ℓ b e 0 c j) w := by
  obtain ⟨j,hj⟩ := trial_rejects T hd hc hb he (project h w)
  exact ⟨j,(reject_iff h _ w).mpr hj⟩

theorem main_ball (H : Scale d ℓ) (ht : SmallMatrix T) (hc : c ∈ cube d) (hb : bounded b)
    (he : ‖e‖ ≤ tau ℓ/(100*d)) (hv : ‖vec v‖ ≤ delta ℓ)
    (hz : z ∈ cube d) (hr : linear v c + 4*(delta ℓ)^3 ≤ linear v z) :
    Covers (cut T ℓ b e (vec v) c none) (graph (rows T) (vec z)) (exp (-ℓ)) := by
  refine main_covers (transposed T) (box_norm H.dim hb)
    (box_norm H.dim (image_bounded H.dim ht hb)) (H.small_add he hv)
    (exp_pos _).le H.main ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (box_norm H.dim ?_) (norm_nonneg _)).trans (err H.dim he)
    intro i
    change |z i - c i| ≤ 1
    linarith only [abs_sub (z i) (c i),on_cube hz i,on_cube hc i]
  · rw [inner_sub_right,inner_vec,inner_vec,tau]
    linarith only [hr]

theorem axis_ball (H : Scale d ℓ) (T : Mat d) (b e Δ : Vec d) (c : Space d)
    (hz : z ∈ cube d) (i : Fin d) (s : Bool) :
    Covers (cut T ℓ b e Δ c (some (false,i,s))) (graph (rows T) (vec z)) (exp (-ℓ)) := by
  apply covers_of_margin
  change ⟪axis i s,vec z⟫ + ⟪(0:Vec d),rows T (vec z)⟫ +
    ‖pair (axis i s) 0‖ * exp (-ℓ) ≤ 1/2
  rw [inner_zero_left]
  have hn := pair_norm (axis i s) 0
  rw [norm_zero,add_zero,axis_norm] at hn
  linarith only [axis_cube hz i s,H.epsilon_le,mul_le_mul_of_nonneg_right hn (exp_pos (-ℓ)).le]

theorem row_ball (H : Scale d ℓ) (ht : SmallMatrix T) (b e Δ : Vec d) (c z : Space d)
    (i : Fin d) (s : Bool) :
    Covers (cut T ℓ b e Δ c (some (true,i,s))) (graph (rows T) (vec z)) (exp (-ℓ)) := by
  apply covers_of_margin
  change ⟪-T (axis i s),vec z⟫ + ⟪axis i s,rows T (vec z)⟫ +
    ‖pair (-T (axis i s)) (axis i s)‖ * exp (-ℓ) ≤ tau ℓ/(4*d)
  rw [inner_neg_left,transposed T (axis i s)]
  have hn := pair_norm (-T (axis i s)) (axis i s)
  rw [norm_neg,axis_norm] at hn
  have hn' : ‖pair (-T (axis i s)) (axis i s)‖ ≤ 2 := by
    linarith only [hn,image_axis H.dim ht i s]
  linarith only [H.row,mul_le_mul_of_nonneg_right hn' (exp_pos (-ℓ)).le]

theorem retained_balls (h : 2*d ≤ n) (H : Scale d ℓ) (ht : SmallMatrix T)
    (hp : P ⊆ cube d) (hc : c ∈ cube d) (hb : bounded b)
    (he : ‖e‖ ≤ tau ℓ/(100*d)) (hv : ‖vec v‖ ≤ delta ℓ) (j : Tag d) :
    ∀ w ∈ padded n T '' retained P v c (delta ℓ),
      Covers (response h T ℓ b e (vec v) c j) w (exp (-ℓ)) := by
  rintro w ⟨z,⟨hz,hr⟩,rfl⟩
  apply covers h
  rcases j with _ | ⟨(_|_),i,s⟩
  · exact main_ball H ht hc hb he hv (hp hz) hr
  · exact axis_ball H T _ _ _ _ (hp hz) i s
  · exact row_ball H ht _ _ _ _ _ i s

end Feasibility.Survivors.Trial
