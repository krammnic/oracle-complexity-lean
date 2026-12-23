import Feasibility.GateImage
import Feasibility.BlockCubeAdvice

/-!
# Forced oracle replies on a labelled path

For every label, even an unused one, the forced cut is a well-defined
function of the two normal blocks and advice. A missing slot has the zero
cut, which never rejects. On occupied slots, compatibility is applied at
the repeated point, after the equality test has been checked.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open Gate BlockWitness FixedReplay
variable {d r n q h g a m D k L l : ℕ} {ι S : Type} {ℓ : ℝ} {T : Mat d}
  {bound : 2*d ≤ n} {R : Request d (Vec n) S} {A : Slots (Vec n) k}
  {W W' : ℕ → Vec n} {C C' : ℕ → Cut (Vec n)} {J : Fin q → Label d k}
  {step : S → Action (Vec n) S} {start : S}

def forced (bound : 2*d ≤ n) (T : Mat d) (ℓ : ℝ) (c : Space d) (A : Slots (Vec n) k)
    (J : Fin q → Label d k) (z b : Vec d) (i : Fin q) :=
  responseAt bound (advice bound T ℓ c A (J i)) z b (mode A (J i))

def stream (C : Fin q → Cut (Vec n)) (i : ℕ) :=
  if h : i < q then C ⟨i,h⟩ else ⟨0,0⟩

@[simp] theorem stream_fin (C : Fin q → Cut (Vec n)) (i : Fin q) : stream C i.val = C i :=
  dif_pos i.isLt

@[simp] theorem stream_fun (C : Fin q → Cut (Vec n)) :
    (fun i : Fin q => stream C i.val) = C := funext (stream_fin C)

theorem Finished.force (hf : Finished step start m q W C l)
    (hc : ∀ i < l, C' i = C i) : Finished step start m q W C' l := by
  obtain ⟨s,a,f,ht,ha,hq,he⟩ := hf
  have hfl : f ≤ l := by rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  exact ⟨s,a,f,ht.congr (fun _ _ => rfl) (fun i hi => hc i (hi.trans_le hfl)),ha,hq,he⟩

theorem Checked.transfer {M : Tag d → Cut (Vec n)}
    (hc : Checked A M J W C l)
    (hw : ∀ i : Fin q, i.val < l → W' i = W i)
    (he : ∀ i : Fin q, i.val < l → C' i = C i) : Checked A M J W' C' l := by
  constructor
  · intro i hi
    rw [hw i hi,he i hi]
    exact hc.1 i hi
  · intro i j hi hj hij
    rw [hw i hi,hw j hj]
    exact hc.2 i j hi hj hij

variable {b z : Vec d} {center : Space d}

theorem Checked.forced_eq
    (hc : Checked A (menu bound T ℓ b z center) J W C l)
    (i : Fin q) (hi : i.val < l) :
    forced bound T ℓ center A J z b i = C i := by
  have he := hc.1 i hi
  unfold forced
  cases h : J i with
  | inl j =>
    rw [h] at he
    change A j = some (W i,C i) at he
    simp [advice,mode,he,responseAt,encodeCut]
  | inr j =>
    rw [h] at he
    exact (fresh_eq _ _ _ _ _ _ _ _).trans he.1.symm

theorem Checked.reject (ha : Admissible R T ℓ r q) (hen : Enumerates A R.table)
    (hc : Checked A (menu bound T ℓ b z center) J W C l)
    (i : Fin q) (hi : i.val < l) : Reject (C i) (W i) := by
  have he := hc.1 i hi
  cases h : J i with
  | inl j =>
    rw [h] at he
    exact (ha.compatible _ _ ((hen _ _).mpr ⟨j,he⟩)).1
  | inr j =>
    rw [h] at he
    exact he.2.1

theorem forced_reply (i : Fin q) (w : Vec n)
    (hr : Reject (forced bound T ℓ center A J z b i) w) :
    Reply A (menu bound T ℓ b z center) w (forced bound T ℓ center A J z b i) (J i) := by
  unfold forced at hr ⊢
  cases h : J i with
  | inl j =>
    rw [h] at hr
    cases hj : A j with
    | none => simp [mode,advice,hj,responseAt,Reject] at hr
    | some v =>
      rcases v with ⟨p,c⟩
      refine ⟨p,?_⟩
      simp [mode,advice,hj,responseAt,encodeCut]
  | inr j =>
    rw [h] at hr
    exact ⟨fresh_eq _ _ _ _ _ _ _ _,hr⟩

theorem accepted_force (hs : Accepted step start m A (menu bound T ℓ b z center) J) :
    ∃ W l, l ≤ q ∧ Finished step start m q W (stream (forced bound T ℓ center A J z b)) l ∧
      Checked A (menu bound T ℓ b z center) J W (stream (forced bound T ℓ center A J z b)) l := by
  obtain ⟨W,C,l,hl,hf,hc⟩ := hs
  have eq (i : Fin q) (hi : i.val < l) :
      stream (forced bound T ℓ center A J z b) i = C i := by
    rw [stream_fin]
    exact hc.forced_eq i hi
  exact ⟨W,l,hl,hf.force (fun i hi => eq ⟨i,hi.trans_le hl⟩ hi),
    hc.transfer (fun _ _ => rfl) eq⟩

end Feasibility.Survivors.Trial
