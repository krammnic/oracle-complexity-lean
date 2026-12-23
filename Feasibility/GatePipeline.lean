import Feasibility.GateMiddle
import Feasibility.BlockCubeBasic

/-!
# Composition with reply construction and strict rejection tests

The two surrounding circuits are arbitrary here. The input to the middle
path is fixed by the first circuit, and the last circuit reads exactly the
queries and replies recovered from the first two stages.
-/
noncomputable section
namespace Feasibility.Survivors.Trial.Raw
open BlockWitness FixedReplay Gate Gate.Circuit
variable {d n r q a g t m D s : ℕ} {ι : Type}
  (F : Circuit (Atom d) ι g a) (O : Wire n q → Atom d ⊕ Fin g)
  (P : Path n q t a ι) (Z : Circuit (Arithmetic.After n q) ι s a)
  (lib : ι → Graph (Fin a) m D) (A b : Vec d)

def enter (p : Fin q → Coeff n) : Arithmetic.Before d n q → Atom d
  | .inl i => .inl (if i = 0 then 0 else -1)
  | .inr (.inl j) => .inr j
  | .inr (.inr (i,none)) => .inl (p i).2
  | .inr (.inr (i,some j)) => .inl ((p i).1 j)

theorem enter_eq (p : Fin q → Coeff n) (j) :
    read A b (enter p j) = Arithmetic.before p A b j := by
  rcases j with i|(_|_)|⟨i,_|k⟩ <;> rfl

def connect : Arithmetic.After n q → Atom d ⊕ Fin (g+t)
  | .inl _ => .inl (.inl 0)
  | .inr (.inl k) => extend t (O k)
  | .inr (.inr (i,j)) => query O P i j

def pipeline := chain (chain F (core P) (ports O)) Z (connect O P)

theorem pipeline_ordered (hf : Earlier F) (hz : Earlier Z) :
    Earlier (pipeline F O P Z) :=
  chain_ordered _ _ _ (chain_ordered _ _ _ hf (ordered P)) hz

def points (s : ℕ) (i : Fin q) := extend s ∘ query O P i
def claims (x : Atom d → ℝ) (y : Fin g → ℝ) := decoded (value x y ∘ O)

theorem claims_value (x : Atom d → ℝ) (y : Fin g → ℝ) (j : Wire n q) :
    value x y (O j) = cutRead (claims O x y) j := (cut_read (value x y ∘ O) j).symm

theorem connect_eq (y : Fin g → ℝ) (z : Fin t → ℝ) :
    value (read A b) (Fin.append y z) ∘ connect O P =
      Arithmetic.after (claims O (read A b) y) (P.queries (claims O (read A b) y) z) := by
  funext j
  rcases j with _|⟨i,_|k⟩|⟨i,k⟩
  · rfl
  · exact extend_value _ _ _ _
  · exact extend_value _ _ _ _
  · exact congrArg (fun x : Vec n => x k)
      (query_eq O P (read A b) y _ (claims_value _ _ _) (fun _ => rfl) z i)

theorem points_eq (y : Fin g → ℝ) (z : Fin t → ℝ) (u : Fin s → ℝ) (i : Fin q) :
    vec (value (read A b) (Fin.append (Fin.append y z) u) ∘ points O P s i) =
      P.queries (claims O (read A b) y) z i := by
  rw [← query_eq O P (read A b) y _ (claims_value _ _ _) (fun _ => rfl) z i]
  apply PiLp.ext
  intro j
  exact extend_value _ _ _ _

theorem pipeline_run (y : Fin g → ℝ) (z : Fin t → ℝ) (u : Fin s → ℝ) :
    Run (pipeline F O P Z) lib (read A b) (Fin.append (Fin.append y z) u) ↔
    (Run F lib (read A b) y ∧ P.Run lib (claims O (read A b) y) z) ∧
    Run Z lib (Arithmetic.after (claims O (read A b) y)
      (P.queries (claims O (read A b) y) z)) u := by
  rw [pipeline,chain_run,chain_run,connect_eq,
    run_core O P (read A b) y _ (claims_value _ _ _) (fun _ => rfl)]

theorem pipeline_maps (C : Fin q → Cut (Vec n))
    (hf : ∀ C', (∃ y, Run F lib (read A b) y ∧ claims O (read A b) y = C') ↔ C' = C)
    (hz : ∀ W, (∃ u, Run Z lib (Arithmetic.after C W) u) ↔
      ∀ i : Fin q, i.val < P.length → Reject (C i) (W i)) (W : Fin q → Vec n) :
    (∃ Y, Run (pipeline F O P Z) lib (read A b) Y ∧
      ∀ i : Fin q, i.val < P.length → vec (value (read A b) Y ∘ points O P s i) = W i) ↔
    ∃ z, P.Run lib C z ∧ (∀ i : Fin q, i.val < P.length → P.queries C z i = W i) ∧
      (∀ i : Fin q, i.val < P.length → Reject (C i) (W i)) := by
  constructor
  · rintro ⟨Y,hY,hW⟩
    obtain ⟨Y',u,rfl⟩ := split_values Y
    obtain ⟨y,z,rfl⟩ := split_values Y'
    rw [pipeline_run] at hY
    have he := (hf _).mp ⟨y,hY.1.1,rfl⟩
    simp only [points_eq,he] at hW
    rw [he] at hY
    refine ⟨z,hY.1.2,hW,fun i hi => ?_⟩
    rw [← hW i hi]
    exact (hz _).mp ⟨u,hY.2⟩ i hi
  · rintro ⟨z,hz',he,hW⟩
    obtain ⟨y,hy,hy'⟩ := (hf C).mpr rfl
    obtain ⟨u,hu⟩ := (hz (P.queries C z)).mpr (by
      intro i hi
      rw [he i hi]
      exact hW i hi)
    refine ⟨Fin.append (Fin.append y z) u,?_,?_⟩
    · rw [pipeline_run,hy']
      exact ⟨⟨hy,hz'⟩,hu⟩
    · simpa only [points_eq,hy'] using he

end Feasibility.Survivors.Trial.Raw
