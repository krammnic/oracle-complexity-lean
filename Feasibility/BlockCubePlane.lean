import Feasibility.BlockCubeReplay

/-!
# Free and frozen normal coordinates

A coordinate permutation specifies the plane. Only its complement,
of dimension d/2, is frozen separately in each copy of a path.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Real FixedReplay BlockWitness MeasureTheory Metric

variable {d m : ℕ} {E : Finset (Fin d)}

abbrev Order (d m : ℕ) := Fin m ⊕ Fin m ≃ Fin d

def order (hd : d = 2*m) (hp : E.card = m) : Order d m :=
  let f := Finset.equivFinOfCardEq hp
  let g := Fintype.equivFinOfCardEq (show Fintype.card {i // i ∉ E} = m by
    rw [Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_fin,hp]; omega)
  (Equiv.sumCongr f.symm g.symm).trans (Equiv.sumCompl (· ∈ E))

theorem order_mem (hd : d = 2*m) (hp : E.card = m) (i : Fin m) :
    order hd hp (.inl i) ∈ E := ((Finset.equivFinOfCardEq hp).symm i).2

def front (θ : Order d m) (x : Vec d) : Vec m := vec (fun i => x (θ (.inl i)))
def back (θ : Order d m) (x : Vec d) : Vec m := vec (fun i => x (θ (.inr i)))

def join (θ : Order d m) (v x : Vec m) : Vec d :=
  vec (fun i => Sum.elim (fun j => x j) (fun j => v j) (θ.symm i))

theorem join_left (θ : Order d m) (v x : Vec m) (i : Fin m) :
    join θ v x (θ (.inl i)) = x i := by simp [join,vec]

theorem join_right (θ : Order d m) (v x : Vec m) (i : Fin m) :
    join θ v x (θ (.inr i)) = v i := by simp [join,vec]

theorem join_parts (θ : Order d m) (x : Vec d) :
    join θ (back θ x) (front θ x) = x := by
  apply PiLp.ext
  intro i
  obtain ⟨j,rfl⟩ := θ.surjective i
  cases j with
  | inl i => exact join_left _ _ _ _
  | inr i => exact join_right _ _ _ _

theorem join_isometry (θ : Order d m) (v : Vec m) : Isometry (join θ v) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← θ.sum_comp,Fintype.sum_sum_type]
  simp [PiLp.sub_apply,join_left,join_right]

theorem join_difference (hd : d = 2*m) (hp : E.card = m) (v x y : Vec m) :
    InPlane (fun i => (join (order hd hp) v y - join (order hd hp) v x) i) E := by
  intro i hi
  obtain ⟨j,rfl⟩ := (order hd hp).surjective i
  cases j with
  | inl j => exact (hi (order_mem hd hp j)).elim
  | inr j => simp only [PiLp.sub_apply,join_right,sub_self]

variable {n q : ℕ} {T : Mat d} {ℓ : ℝ} {S : Type*} {h : 2*d ≤ n}
  {step : S → Action (Vec n) S} {R : Request d (Vec n) S}

/-- The preconditions of a one-cut request, extracted from its failure. -/
structure Admissible (R : Request d (Vec n) S) (T : Mat d) (ℓ : ℝ) (m q : ℕ) : Prop where
  subset : R.body ⊆ cube d
  compact : IsCompact R.body
  convex : Convex ℝ R.body
  mass : 0 < volume.real R.body
  size : R.plane.card = m
  table : Small R.table (blocks d ℓ * q + 1)
  compatible : Compatible R.table (padded n T '' R.body) (exp (-ℓ))

theorem admissible (hn : ¬OneCut step (padded n T) centroid (exp (-ℓ)) ℓ m q R) :
    Admissible R T ℓ m q := by
  unfold OneCut at hn
  push_neg at hn
  obtain ⟨hs,hk,hv,hm,hp,ht,hc,_⟩ := hn
  exact ⟨hs,hk,hv,hm,hp,ht,hc⟩

def radius (d : ℕ) (ℓ : ℝ) := tau ℓ/(100*d)

theorem Scale.radius_pos (H : Scale d ℓ) : 0 < radius d ℓ := by
  have := H.dim
  exact div_pos (tau_pos _) (by positivity)

theorem Scale.radius_le (H : Scale d ℓ) : radius d ℓ ≤ delta ℓ := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast H.dim
  have he : 1 ≤ 100*(d:ℝ) := by linarith
  apply (div_le_self (tau_pos ℓ).le he).trans
  exact pow_le_of_le_one (delta_pos _).le (by linarith only [H.delta_le]) (by norm_num)

namespace Admissible
variable (D : Admissible R T ℓ m q) (hd : d = 2*m) (H : Scale d ℓ)

def center (w : Cube.NoisyDraw d) : Vec m :=
  front (order hd D.size) (-T (Cube.noisyVector w))

def frozen (w : Cube.NoisyDraw d) : Vec m :=
  back (order hd D.size) (-T (Cube.noisyVector w))

def reconstruct (w : Cube.NoisyDraw d) := join (order hd D.size) (D.frozen hd w)

theorem centered (w : Cube.NoisyDraw d) :
    D.reconstruct hd w (D.center hd w) = -T (Cube.noisyVector w) := join_parts _ _

theorem isometry (w : Cube.NoisyDraw d) : Isometry (D.reconstruct hd w) := join_isometry _ _

theorem error {w : Cube.NoisyDraw d} {z : Vec m} (hz : z ∈ ball (D.center hd w) (radius d ℓ)) :
    ‖D.reconstruct hd w z + T (Cube.noisyVector w)‖ ≤ tau ℓ/(100*d) := by
  rw [← sub_neg_eq_add, ← D.centered hd w, ← dist_eq_norm, (D.isometry hd w).dist_eq]
  exact (mem_ball.mp hz).le

include H in
theorem runs (step : S → Action (Vec n) S) (h : 2*d ≤ n) (w : Cube.NoisyDraw d)
    (z : Vec m) (hz : z ∈ ball (D.center hd w) (radius d ℓ)) :
    Replay step h T ℓ q R (Cube.noisyVector w) (D.reconstruct hd w z) :=
  run_near step h q H.dim (centroid_mem D.subset D.compact D.convex D.mass)
    (sample_bounded w) (D.error hd hz)

include H in
theorem failed (ht : SmallMatrix T) (hn : ¬OneCut step (padded n T) centroid (exp (-ℓ)) ℓ m q R)
    {w : Cube.NoisyDraw d} {x y : Vec m} (hx : x ∈ ball (D.center hd w) (radius d ℓ))
    (hr : Replay step h T ℓ q R (Cube.noisyVector w) (D.reconstruct hd w y)) :
    ¬ (delta ℓ/2 < ‖y-x‖ ∧ ‖y-x‖ < delta ℓ) := by
  have he : ‖y-x‖ = ‖D.reconstruct hd w y - D.reconstruct hd w x‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm,(D.isometry hd w).dist_eq]
  rw [he]
  exact no_annulus H ht (sample_bounded w) (D.error hd hx) hn
    (join_difference hd D.size _ x y) hr

end Admissible
end Feasibility.Survivors.Trial
