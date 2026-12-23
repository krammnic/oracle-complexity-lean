import Feasibility.GateContinuation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Selecting a replayable germ by category

Fix a column b and let the trial perturbation vary in the free
coordinates only. At least one labeled path has a relatively open
piece of its equation manifold. The argument uses neither a measure
on the perturbation nor semialgebraic cell decomposition. The
selected label may depend on b. Its projection can therefore be used
in the subsequent finite covering argument over b.
-/

noncomputable section
namespace Feasibility.Gate
open TopologicalSpace Set Filter Topology Metric Function

universe v
variable {X : Type v} {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem countable_pieces {O H Z : Set X} (ho : IsOpen O) (hh : IsClosed H)
    (u : X → E)
    (hi : ∀ x ∈ O ∩ H, ∃ W ∈ 𝓝 x, InjOn u (Z ∩ W)) :
    ∃ (J : Type v) (_ : Countable J) (K W : J → Set X),
      O ∩ H ⊆ ⋃ j, K j ∧ ∀ j, IsCompact (K j) ∧ K j ⊆ O ∩ H ∧
        IsOpen (W j) ∧ K j ⊆ W j ∧ InjOn u (Z ∩ W j) := by
  letI : ProperSpace X := FiniteDimensional.proper_real X
  have loc (x : ↥(O ∩ H)) : ∃ r : ℝ, 0 < r ∧ closedBall x.val r ⊆ O ∧
      ∃ W : Set X, IsOpen W ∧ closedBall x.val r ⊆ W ∧ InjOn u (Z ∩ W) := by
    obtain ⟨A,hA,hU⟩ := hi x.val x.property
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem (ho.mem_nhds x.property.1) (interior_mem_nhds.mpr hA))
    exact ⟨r,hr,hs.trans inter_subset_left,interior A,isOpen_interior,
      hs.trans inter_subset_right,hU.mono (inter_subset_inter_right _ interior_subset)⟩
  choose r hr hro hW using loc
  choose W hw hrw hu using hW
  obtain ⟨T,hT,he⟩ := isOpen_iUnion_countable
    (fun x : ↥(O ∩ H) => ball x.val (r x)) (fun _ => isOpen_ball)
  refine ⟨↥T,hT.to_subtype,fun x => closedBall x.val.val (r x.val) ∩ H,fun x => W x.val,?_,?_⟩
  · intro x hx
    have h : x ∈ ⋃ i : ↥(O ∩ H), ball i.val (r i) :=
      mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
    rw [← he] at h
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp h
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,ball_subset_closedBall hx',hx.2⟩
  · exact fun x => ⟨(isCompact_closedBall _ _).inter_right hh,
      fun _ hy => ⟨hro x.val hy.1,hy.2⟩,hw x.val,
      inter_subset_left.trans (hrw x.val),hu x.val⟩

/-- A countable family of locally closed labeled paths covers an open
ball in projection. Local injectivity on the larger equation set lifts
a Baire interior point into a full germ on that set. -/
theorem path_germ [Countable ι] {U : Set E} (hoU : IsOpen U) (hne : U.Nonempty)
    (u : X → E) (hc : Continuous u) (O H Z : ι → Set X)
    (ho : ∀ i, IsOpen (O i)) (hh : ∀ i, IsClosed (H i))
    (hin : ∀ i, O i ∩ H i ⊆ Z i)
    (hi : ∀ i, ∀ x ∈ O i ∩ H i, ∃ W ∈ 𝓝 x, InjOn u (Z i ∩ W))
    (hcover : ∀ t ∈ U, ∃ i x, x ∈ O i ∩ H i ∧ u x = t) :
    ∃ i x, u x ∈ U ∧ x ∈ O i ∩ H i ∧ ∀ᶠ y in 𝓝[Z i] x, y ∈ O i ∩ H i := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose J hJ K W hcov hK using fun i => countable_pieces (ho i) (hh i) u (Z:=Z i) (hi i)
  letI (i : ι) : Countable (J i) := hJ i
  let A : Option (Σ i, J i) → Set E
    | none => Uᶜ
    | some ⟨i,j⟩ => u '' K i j
  have hac : ∀ a, IsClosed (A a) := by
    rintro (_ | ⟨i,j⟩)
    · exact hoU.isClosed_compl
    · exact ((hK i j).1.image hc).isClosed
  have hfull : ⋃ a, A a = univ := by
    apply eq_univ_of_forall
    intro t
    by_cases ht : t ∈ U
    · obtain ⟨i,x,hx,rfl⟩ := hcover t ht
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov i hx)
      exact mem_iUnion.mpr ⟨some ⟨i,j⟩,x,hj,rfl⟩
    · exact mem_iUnion.mpr ⟨none,ht⟩
  obtain ⟨t,hu,ha⟩ := (dense_iUnion_interior_of_closed hac hfull).inter_open_nonempty _ hoU hne
  obtain ⟨a,hta⟩ := mem_iUnion.mp ha
  rcases a with (_ | ⟨i,j⟩)
  · exact (show t ∈ Uᶜ from interior_subset hta) hu |>.elim
  have ht : t ∈ u '' K i j := interior_subset hta
  obtain ⟨x,hx,rfl⟩ := ht
  obtain ⟨_,hp,hw,hkw,hij⟩ := hK i j
  refine ⟨i,x,hu,hp hx,?_⟩
  have hc' : ∀ᶠ y in 𝓝 x, u y ∈ u '' K i j :=
    hc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hta)
  filter_upwards [self_mem_nhdsWithin,hc'.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (hw.mem_nhds (hkw hx))] with y hy hy' hyw
  obtain ⟨z,hz,he⟩ := hy'
  have he' : z = y := hij ⟨hin i (hp hz), hkw hz⟩ ⟨hy,hyw⟩ he
  exact he' ▸ hp hz


/-- The remaining equations (zero tests and repeats) can be numerous.
Only the primary equations and strict guards enter the connected sheet. -/
structure Branch (u : X → E) (F J K : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  W : Set X
  openW : IsOpen W
  g : X → F
  analytic : ∀ x, AnalyticAt ℝ g x
  rank : ∀ x ∈ W, g x = 0 → Bijective (fderiv ℝ (fun y => (u y,g y)) x)
  zero : J → X → ℝ
  fresh : K → X → ℝ
  zeroAnalytic : ∀ i x, AnalyticAt ℝ (zero i) x
  freshAnalytic : ∀ i x, AnalyticAt ℝ (fresh i) x

namespace Branch
variable {u : X → E} {J K : Type*} [Fintype K] (B : Branch u F J K)

def level := {x ∈ B.W | B.g x = 0}
def strict := B.W ∩ ⋂ i, {x | B.fresh i x ≠ 0}
def equalities := {x | B.g x = 0} ∩ ⋂ i, {x | B.zero i x = 0}
def path := B.strict ∩ B.equalities

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [Fintype K] in
theorem path_le : B.path ⊆ B.level := fun _ h => ⟨h.1.1,h.2.1⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
theorem strict_open : IsOpen B.strict := by
  apply B.openW.inter
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x =>
    (B.freshAnalytic i x).continuousAt) continuous_const

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [Fintype K] in
theorem equalities_closed : IsClosed B.equalities := by
  apply (isClosed_eq (continuous_iff_continuousAt.mpr fun x =>
    (B.analytic x).continuousAt) continuous_const).inter
  apply isClosed_iInter
  intro i
  exact isClosed_eq (continuous_iff_continuousAt.mpr fun x =>
    (B.zeroAnalytic i x).continuousAt) continuous_const

omit [FiniteDimensional ℝ E] [Fintype K] in
theorem local_injective (hu : ∀ x, AnalyticAt ℝ u x) {x : X} (hx : x ∈ B.path) :
    ∃ W ∈ 𝓝 x, InjOn u (B.level ∩ W) := by
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  let G := fun y => (u y,B.g y)
  let e : X ≃L[ℝ] E × F := (LinearEquiv.ofBijective (fderiv ℝ G x).toLinearMap
    (B.rank x hx.1.1 hx.2.1)).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt G (e : X →L[ℝ] E × F) x :=
    ((hu x).prod (B.analytic x)).hasStrictFDerivAt
  let H := hd.toPartialHomeomorph G
  refine ⟨H.source, H.open_source.mem_nhds hd.mem_toPartialHomeomorph_source,?_⟩
  intro y hy z hz h
  apply H.injOn hy.2 hz.2
  exact Prod.ext h (hy.1.2.trans hz.1.2.symm)

def sheet (x : X) := connectedComponentIn B.level x

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [Fintype K] in
def regular (hu : ∀ x, AnalyticAt ℝ u x) (x : X) : Level (B.sheet x) u B.g where
  W := B.W
  guards := B.openW
  component := fun _ hy => connectedComponentIn_eq hy
  projection := fun y _ => hu y
  equations := fun y _ => B.analytic y
  rank := fun y hy =>
    let h : y ∈ B.level := connectedComponentIn_subset _ _ hy
    B.rank y h.1 h.2

omit [FiniteDimensional ℝ E] in
theorem dense (hu : ∀ x, AnalyticAt ℝ u x) (x : X) (hx : x ∈ B.path)
    (h : ∀ᶠ y in 𝓝[B.level] x, y ∈ B.path) :
    B.sheet x ⊆ closure (B.sheet x ∩ B.path) := by
  have hD : x ∈ B.sheet x := mem_connectedComponentIn (B.path_le hx)
  have hs : B.sheet x ⊆ B.level := connectedComponentIn_subset _ _
  have hz (i : J) : ∀ y ∈ B.sheet x, B.zero i y = 0 := by
    apply (B.regular hu x).continuation (fun y _ => B.zeroAnalytic i y) hD
    exact (h.filter_mono (nhdsWithin_mono x hs)).mono fun _ hy => mem_iInter.mp hy.2.2 i
  apply ((B.regular hu x).avoid B.fresh (fun i y _ => B.freshAnalytic i y)
    hD (fun i => mem_iInter.mp hx.1.2 i)).trans
  apply closure_mono
  rintro y ⟨hy,hn⟩
  exact ⟨hy,⟨(hs hy).1,mem_iInter.mpr hn⟩,(hs hy).2,mem_iInter.mpr fun i => hz i y hy⟩

/-- For each fixed choice of the other parameters, every nonempty open
trial domain contains a point whose path is dense on the whole sheet.
The trial domain only enters the selection, not the definition of the
sheet or its noncollision constraints. -/
theorem select [Countable ι] (branches : ι → Branch u F J K)
    (hu : ∀ x, AnalyticAt ℝ u x) {U : Set E} (hoU : IsOpen U) (hne : U.Nonempty)
    (hcover : ∀ t ∈ U, ∃ i x, x ∈ (branches i).path ∧ u x = t) :
    ∃ i x, u x ∈ U ∧ x ∈ (branches i).path ∧
      (branches i).sheet x ⊆ closure ((branches i).sheet x ∩ (branches i).path) := by
  obtain ⟨i,x,ht,hx,h⟩ := path_germ hoU hne u
    (continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt)
    (fun i => (branches i).strict) (fun i => (branches i).equalities)
    (fun i => (branches i).level) (fun i => (branches i).strict_open)
    (fun i => (branches i).equalities_closed) (fun i => (branches i).path_le)
    (fun i _ hx => (branches i).local_injective hu hx) hcover
  exact ⟨i,x,ht,hx,(branches i).dense hu x hx h⟩

end Branch
end Feasibility.Gate
