import Feasibility.BlockCubeLabels
import Feasibility.BlockCubePrimal

/-!
# Coefficients and polynomial tests for an individual reply

After choosing the reply label, the description uses only one of four
modes and n+1 real coefficients. For a main cut these are the padded
graph center and the negative margin. For all other valid labels these
are the stored normal and offset. Only the main cut has a normal that
depends on the trial column or the free coordinates.
-/
noncomputable section
namespace Feasibility.Survivors.Trial
open FixedReplay BlockWitness Grid
open scoped RealInnerProductSpace

variable {d n k : ℕ}

def normalMap (h : 2*d ≤ n) : Vec d × Vec d →ₗ[ℝ] Vec n where
  toFun z := inject h (-FixedReplay.pair z.1 z.2)
  map_add' := by
    intro x y
    apply ext_inner_right ℝ
    intro w
    rw [inner_add_left,pairing,pairing,pairing,inner_neg_left,inner_neg_left,inner_neg_left]
    change -⟪FixedReplay.pair x.1 x.2 + FixedReplay.pair y.1 y.2,project h w⟫ = _
    rw [inner_add_left,neg_add]
  map_smul' := by
    intro a x
    apply ext_inner_right ℝ
    intro w
    rw [RingHom.id_apply,real_inner_smul_left,pairing,pairing,inner_neg_left,inner_neg_left]
    change -⟪a • FixedReplay.pair x.1 x.2,project h w⟫ = _
    rw [real_inner_smul_left,mul_neg]

inductive Mode where
  | prior
  | missing
  | main
  | fixed

def mode (A : Slots (Vec n) k) : Label d k → Mode
  | .inl i => if (A i).isSome then .prior else .missing
  | .inr none => .main
  | .inr (some _) => .fixed

abbrev Coeff (n : ℕ) := Vec n × ℝ

def encodeCut (c : Cut (Vec n)) : Coeff n := (c.a,c.b)

def advice (h : 2*d ≤ n) (T : Mat d) (ℓ : ℝ) (c : Space d) (A : Slots (Vec n) k) :
    Label d k → Coeff n
  | .inl i => match A i with
    | none => (0,0)
    | some (_,a) => encodeCut a
  | .inr none => (padded n T c,-(2*tau ℓ))
  | .inr (some j) => encodeCut (menu h T ℓ 0 0 c (some j))

def responseAt (h : 2*d ≤ n) (p : Coeff n) (z b : Vec d) : Mode → Cut (Vec n)
  | .main => ⟨normalMap h (z,b),⟪normalMap h (z,b),p.1⟫ + p.2⟩
  | _ => ⟨p.1,p.2⟩

def margin (w : Vec n) (c : Cut (Vec n)) : Mode → ℝ
  | .prior => 1
  | .missing => -1
  | _ => ⟪c.a,w⟫ - c.b

def guardAt (h : 2*d ≤ n) (p : Coeff n) (z b : Vec d) (w : Vec n) (j : Mode) :=
  margin w (responseAt h p z b j) j

theorem main_eq (h : 2*d ≤ n) (T : Mat d) (ℓ : ℝ) (c : Space d) (z b : Vec d) :
    responseAt h (padded n T c,-(2*tau ℓ)) z b .main = menu h T ℓ b z c none := by
  have hp : perturbed T b (z + T b) 0 = FixedReplay.pair z b := by
    unfold perturbed
    congr 1
    abel
  have hw : ⟪normalMap h (z,b),padded n T c⟫ =
      -⟪FixedReplay.pair z b,graph (rows T) (vec c)⟫ := by
    change ⟪inject h (-FixedReplay.pair z b),padded n T c⟫ = _
    rw [pairing,project_padded,inner_neg_left]
  simp only [responseAt,hw,menu,response,cut,hp,padCut,mainCut,neg_add]
  rfl

theorem fresh_eq (h : 2*d ≤ n) (T : Mat d) (ℓ : ℝ) (c : Space d) (A : Slots (Vec n) k)
    (z b : Vec d) (j : Tag d) :
    responseAt h (advice h T ℓ c A (.inr j)) z b (mode A (.inr j)) = menu h T ℓ b z c j := by
  rcases j with _ | ⟨(_|_),i,s⟩
  · exact main_eq h T ℓ c z b
  · rfl
  · rfl

variable {I : Type} {p : (I → ℝ) → Coeff n} {z b : (I → ℝ) → Vec d}
  {w : (I → ℝ) → Vec n}

theorem normal_degree (h : 2*d ≤ n) (hp : VectorPoly 1 p) (hz : VectorPoly 1 z)
    (hb : VectorPoly 1 b) (j : Mode) :
    VectorPoly 1 (fun x => (responseAt h (p x) (z x) (b x) j).a) := by
  cases j
  · exact hp.fst
  · exact hp.fst
  · exact (hz.product hb).map (normalMap h)
  · exact hp.fst

theorem offset_degree (h : 2*d ≤ n) (hp : VectorPoly 1 p) (hz : VectorPoly 1 z)
    (hb : VectorPoly 1 b) (j : Mode) :
    Poly 2 (fun x => (responseAt h (p x) (z x) (b x) j).b) := by
  have he : Poly 2 (fun x => (p x).2) := (hp (LinearMap.snd _ _ _)).up (by decide)
  cases j
  · exact he
  · exact he
  · exact (((hz.product hb).map (normalMap h)).dot hp.fst).add he
  · exact he

theorem guard_degree (h : 2*d ≤ n) (hp : VectorPoly 1 p) (hz : VectorPoly 1 z)
    (hb : VectorPoly 1 b) (hw : VectorPoly 1 w) (j : Mode) :
    Poly 2 (fun x => guardAt h (p x) (z x) (b x) (w x) j) := by
  cases j
  · exact (Poly.const 1).up (by decide)
  · exact (Poly.const (-1)).up (by decide)
  · exact ((normal_degree h hp hz hb .main).dot hw).sub (offset_degree h hp hz hb .main)
  · exact ((normal_degree h hp hz hb .fixed).dot hw).sub (offset_degree h hp hz hb .fixed)

end Feasibility.Survivors.Trial
