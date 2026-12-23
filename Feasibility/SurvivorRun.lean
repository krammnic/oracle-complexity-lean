import Feasibility.SurvivorScale
import Feasibility.SurvivorTable
import Feasibility.Charges

/-!
# From local cuts to a single terminating execution

The local input deals with one starting state and one block. Neither
a long surviving interaction nor a bound on its total cost is assumed.
All volumes are Lebesgue measures on the parameter coordinates.
-/

noncomputable section
namespace Feasibility.Survivors
open MeasureTheory FixedReplay

variable {d m n q : ℕ} {l ε α : ℝ}
variable {X S : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {step : S → Action X S} {start : S} {embed : Space d → X} {allowed : X → Prop}

def Live (embed : Space d → X) (j : ℕ) (Q : Set X) : Prop :=
  ∃ P : Set (Space d), P ⊆ cube d ∧ IsCompact P ∧ Convex ℝ P ∧
    mass d j ≤ volume.real P ∧ Q = embed '' P

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem initial (embed : Space d → X) : Live embed 0 (embed '' cube d) := by
  refine ⟨cube d,Set.Subset.rfl,isCompact_Icc,convex_Icc _ _,?_,rfl⟩
  simp [cube_mass,mass]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
theorem survives (ha : ∀ z ∈ cube d, allowed (embed z))
    (j : ℕ) (Q : Set X) (hl : Live embed j Q) : ∃ z ∈ Q, allowed z := by
  obtain ⟨P,hP,_,_,hv,rfl⟩ := hl
  obtain ⟨z,hz⟩ := nonempty_of_measureReal_ne_zero (ne_of_gt
    (lt_of_lt_of_le (show 0 < mass d j by unfold mass; positivity) hv))
  exact ⟨embed z,⟨z,hz,rfl⟩,ha z (hP hz)⟩

/-- Weak form of the central halfspace inequality, for the chosen center rule. -/
def Depth (center : Set (Space d) → Space d) : Prop :=
  ∀ P, P ⊆ cube d → IsCompact P → Convex ℝ P → 0 < volume.real P →
    ∀ v, volume.real P / 3 ≤ volume.real (side P (linear v) (linear v (center P)))

structure Request (d : ℕ) (X S : Type*) where
  body : Set (Space d)
  table : Table X
  plane : Finset (Fin d)
  state : S

def retained (P : Set (Space d)) (v c : Space d) (δ : ℝ) :=
  side P (linear v) (linear v c + 4*δ^3)

/-- The one-cut assertion in Appendix E for an individual request.
The table may contain extra replies. Its eventual support bound is proved separately. -/
def OneCut (step : S → Action X S) (embed : Space d → X) (center : Set (Space d) → Space d)
    (ε l : ℝ) (m q : ℕ) (R : Request d X S) : Prop :=
  R.body ⊆ cube d → IsCompact R.body → Convex ℝ R.body → 0 < volume.real R.body →
  R.plane.card = m → Small R.table (blocks d l * q + 1) →
  Compatible R.table (embed '' R.body) ε →
  ∃ (v : Space d) (U : Table X) (t : S) (a b : ℕ),
    InPlane v R.plane ∧ (delta l/2)^2 ≤ ∑ i, (v i)^2 ∧
    Extends U R.table ∧ Compatible U (embed '' retained R.body v (center R.body) (delta l)) ε ∧
    Recorded step U R.state t a b ∧ a ≤ d*q ∧ b ≤ q ∧
    (Failed U (step t) ∨ a = d*q ∨ b = q)

variable {center : Set (Space d) → Space d}

/-- Recover the precise block invariant used in the fixed-map replay. -/
theorem hard_blocks (hd : 1 ≤ d) (hm : 2*m = d)
    (hl : 8 * (Real.log d + 6) ≤ l) (hc : Depth center)
    (hcut : ∀ R, OneCut step embed center ε l m q R) :
    HardBlocks step ε (blocks d l) (d*q) q (Live embed) := by
  intro j hj Q T hQ hT ht s
  obtain ⟨P,hp,hk,hv,hmass,rfl⟩ := hQ
  have hbig := (above_threshold hd hm hl hj.le).trans_le hmass
  have hpos := lt_of_le_of_lt (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (delta_pos l).le) _) hbig
  obtain ⟨E,hE,hw⟩ := wide_plane hd (delta_pos l) hm.le hk hp hbig
  have hsmall : Small T (blocks d l * q + 1) := by
    obtain ⟨L,hL,hdom⟩ := hT
    exact ⟨L,(hL.trans (Nat.mul_le_mul_right q hj.le)).trans (Nat.le_succ _),hdom⟩
  obtain ⟨v,U,t,a,b,he,hv',hex,hu,hr,ha,hb,hstop⟩ :=
    hcut ⟨P,T,E,s⟩ hp hk hv hpos hE hsmall ht
  let P' := retained P v (center P) (delta l)
  have hsub : P' ⊆ P := Set.inter_subset_left
  have hvol : volume.real P / 4 ≤ volume.real P' :=
    retain_quarter hd (delta_pos l) (small_delta hd hl) hk hv (linear v) _
      (hc P hp hk hv hpos v) (hw v he hv')
  have hm' : mass d (j+1) ≤ volume.real P' := by
    rw [show mass d (j+1) = mass d j / 4 by unfold mass; rw [pow_succ]; ring]
    exact (div_le_div_of_nonneg_right hmass (by norm_num)).trans hvol
  have hnew : Live embed (j+1) (embed '' P') :=
    ⟨P',hsub.trans hp,compact_side hk _ _,convex_side hv _ _,hm',rfl⟩
  rcases hstop with hfail | hdone
  · exact ⟨embed '' P',U,t,a,b,Set.image_mono hsub,hnew,hex,hu,hr,ha,hb,Or.inl hfail⟩
  obtain ⟨V,hV,hvalid,hrec,L,hL,hdom⟩ := hr.prune hT hex hu
  refine ⟨embed '' P',V,t,a,b,Set.image_mono hsub,hnew,hV,hvalid,hrec,ha,hb,
    Or.inr ⟨hdone,L,?_,hdom⟩⟩
  rw [Nat.succ_mul]
  exact hL.trans (Nat.add_le_add_left hb _)

def Terminates (step : S → Action X S) (start : S) (allowed : X → Prop) (ε : ℝ) :=
  ∀ z, allowed z → ∀ O, Valid O z ε → ∃ (k : ℕ) (w : X), step (run step O start k).1 = .output w

/-- The floor rounding can be absorbed without charging a fictitious output query. -/
theorem charge_rate (hn : 0 < n) (hα : 0 < α) (hl : 0 < l)
    (hd : (n:ℝ)/4 ≤ d) (hj : 2 ≤ (d:ℝ)*l/64) (hq : 2 ≤ α*min (d:ℝ) l)
    {p : S × ℕ × ℕ} (h : blocks d l * (d * calls d l α) ≤ charge n p) :
    α/16384 * (n:ℝ)^2 * l * min (n:ℝ) l ≤ p.2.1 + (n:ℝ)*p.2.2 := by
  unfold charge blocks calls at h
  have he : (⌊(d:ℝ)*l/64⌋₊:ℝ) * (d * (⌊α*min (d:ℝ) l⌋₊:ℝ)) ≤
      (p.2.1:ℝ) + (n:ℝ)*p.2.2 := by exact_mod_cast h
  have hh := Charges.block_rate (Q := (p.2.2:ℝ)-1) (T := (p.2.1:ℝ))
    (Nat.cast_pos.mpr hn) hα hl hd hj hq (by simpa only [sub_add_cancel] using he)
  linarith only [hh]

/-- A single valid oracle witnesses the deterministic charge at termination. -/
theorem fixed_charge (hn : 0 < n) (hd : 1 ≤ d) (hm : 2*m = d) (hdn : d ≤ n)
    (hnd : (n:ℝ)/4 ≤ d) (hl : 8 * (Real.log d + 6) ≤ l) (hα : 0 < α)
    (hj : 2 ≤ (d:ℝ)*l/64) (hq : 2 ≤ α*min (d:ℝ) l)
    (hε : 0 ≤ ε) (ha : ∀ z ∈ cube d, allowed (embed z)) (hc : Depth center)
    (hcut : ∀ R, OneCut step embed center ε l m (calls d l α) R)
    (hs : Correct step start allowed ε) (ht : Terminates step start allowed ε) :
    ∃ (z : X) (O : Table X) (k : ℕ) (w : X),
      z ∈ embed '' cube d ∧ allowed z ∧ Valid O z ε ∧ step (run step O start k).1 = .output w ∧
      ‖w-z‖ ≤ ε ∧ α/16384 * (n:ℝ)^2 * l * min (n:ℝ) l ≤
      ((run step O start k).2.1:ℝ) + (n:ℝ)*(run step O start k).2.2 := by
  have hl' : 0 < l := by
    linarith only [hl,Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)]
  obtain ⟨z,O,k,w,hz,hallow,hv,ho,hw,hpay⟩ := terminating_cost hε hs (initial embed)
    (fun j _ => survives ha j) (hard_blocks hd hm hl hc hcut) (Nat.mul_le_mul_right _ hdn) ht
  exact ⟨z,O,k,w,hz,hallow,hv,ho,hw,charge_rate hn hα hl' hnd hj hq hpay⟩

end Feasibility.Survivors
