import Feasibility.BlockLift

/-!
# Lifting regular components to auxiliary graph equations

The evaluation graph maps a sheet bijectively and continuously onto a
component of the augmented level. The last output replaces the original
objective, so the objective in the ambient KKT equations is linear.
-/
noncomputable section
namespace Feasibility.BlockWitness.Wires
open Set Function
variable {p n m c : ℕ} {δ : ℝ} {f : Vec p → ℝ}

def split (p n : ℕ) : Vec (p+n) ≃L[ℝ] Vec p × Vec n :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Vec,Module.finrank_prod])

def base (p n : ℕ) : Vec (p+n) →L[ℝ] Vec p :=
  (ContinuousLinearMap.fst ℝ _ _).comp (split p n).toContinuousLinearMap

variable (A : Wires p n f)

def sectionMap (x : Vec p) := (split p n).symm (x,A.eval x)

def output : Vec (p+n) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) A.out).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (split p n).toContinuousLinearMap)

def joint (G : Vec p → Vec c) (z : Vec (p+n)) :=
  (split c n).symm (G (base p n z), A.equations (split p n z))

@[simp] theorem split_section (x : Vec p) :
    split p n (A.sectionMap x) = (x,A.eval x) := by simp [sectionMap]

@[simp] theorem base_section (x : Vec p) :
    base p n (A.sectionMap x) = x := congrArg Prod.fst (A.split_section x)

@[simp] theorem output_section (x : Vec p) : A.output (A.sectionMap x) = f x := by
  change (split p n (A.sectionMap x)).2 A.out = f x
  rw [A.split_section]
  exact A.value x

theorem continuous_section : Continuous A.sectionMap :=
  (split p n).symm.continuous.comp (continuous_id.prodMk A.cont)

theorem joint_zero (G : Vec p → Vec c) (z : Vec (p+n)) :
    A.joint G z = 0 ↔ G (base p n z) = 0 ∧ A.sectionMap (base p n z) = z := by
  rw [joint,← (split c n).injective.eq_iff,ContinuousLinearEquiv.apply_symm_apply,map_zero]
  rw [← (split p n).injective.eq_iff,A.split_section]
  change (G (base p n z), A.equations ((split p n z).1,(split p n z).2)) = (0,0) ↔ _
  rw [Prod.mk.injEq,A.graph]
  exact and_congr_right fun _ => ⟨fun h => Prod.ext rfl h.symm,
    fun h => (congrArg Prod.snd h).symm⟩

theorem compact {D : Set (Vec p)} {x : Vec p}
    (h : IsCompact {y ∈ D | f x / 2 ≤ f y}) :
    IsCompact {z ∈ A.sectionMap '' D | A.output (A.sectionMap x) / 2 ≤ A.output z} := by
  rw [show {z ∈ A.sectionMap '' D | A.output (A.sectionMap x) / 2 ≤ A.output z} =
    A.sectionMap '' {y ∈ D | f x / 2 ≤ f y} by
    ext z
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hz⟩
      exact ⟨y,⟨hy,by simpa using hz⟩,rfl⟩
    · rintro ⟨y,⟨hy,ha⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,by simpa using ha⟩]
  exact h.image A.continuous_section

theorem component {W D : Set (Vec p)} {x : Vec p} {G : Vec p → Vec c}
    (hx : x ∈ D) (hc : IsPreconnected D)
    (hD : D = connectedComponentIn {y ∈ W | G y = 0} x) :
    A.sectionMap '' D =
      connectedComponentIn {z ∈ base p n ⁻¹' W | A.joint G z = 0} (A.sectionMap x) := by
  let F := {z ∈ base p n ⁻¹' W | A.joint G z = 0}
  let E := connectedComponentIn F (A.sectionMap x)
  have h₁ : D ⊆ {y ∈ W | G y = 0} := by rw [hD]; exact connectedComponentIn_subset _ _
  have h₂ : A.sectionMap '' D ⊆ F := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨?_,(A.joint_zero _ _).mpr ?_⟩
    · rw [mem_preimage,A.base_section]; exact (h₁ hy).1
    · rw [A.base_section]; exact ⟨(h₁ hy).2,rfl⟩
  have hs : A.sectionMap '' D ⊆ E := (hc.image _ A.continuous_section.continuousOn)
    |>.subset_connectedComponentIn ⟨x,hx,rfl⟩ h₂
  have he : E ⊆ F := connectedComponentIn_subset _ _
  have ht : x ∈ base p n '' E := ⟨A.sectionMap x, hs ⟨x,hx,rfl⟩, A.base_section _⟩
  have hsub : base p n '' E ⊆ D := by
    rw [hD]
    apply ((show IsPreconnected E from isPreconnected_connectedComponentIn).image _
      (base p n).continuous.continuousOn).subset_connectedComponentIn ht
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(he hz).1, ((A.joint_zero _ _).mp (he hz).2).1⟩
  exact Subset.antisymm hs fun z hz =>
    ⟨base p n z,hsub ⟨z,hz,rfl⟩,((A.joint_zero _ _).mp (he hz).2).2⟩

variable {C : Sheet (Vec p) m δ} (A : Wires p n C.f)

def sheet : Sheet (Vec (p+n)) m δ where
  D := A.sectionMap '' C.D
  trial := A.sectionMap C.trial
  mem := ⟨_,C.mem,rfl⟩
  connected := C.connected.image _ A.continuous_section.continuousOn
  u := C.u ∘ base p n
  projection := C.projection.comp (base p n).continuous
  paths := A.sectionMap '' C.paths
  dense := (image_mono C.dense).trans (image_closure_subset_closure_image A.continuous_section)
  noReplay := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [comp_apply,A.base_section] using C.noReplay y hy
  f := A.output
  positive := by simpa using C.positive
  cont := A.output.continuous.continuousOn
  compact := A.compact C.compact

theorem trial : (A.sheet (C := C)).u (A.sheet (C := C)).trial = C.u C.trial := by
  change C.u (base p n (A.sectionMap C.trial)) = _
  rw [A.base_section]


theorem triangular (u : Vec p →L[ℝ] Vec m) (g : Vec p →L[ℝ] Vec c)
    (h : Vec p × Vec n →L[ℝ] Vec n) (hu : Bijective (fun x => (u x,g x)))
    (hh : Bijective (fun z => h (0,z))) :
    Bijective (fun y : Vec (p+n) =>
      (u (base p n y),(split c n).symm (g (base p n y),h (split p n y)))) := by
  have hadd (y : Vec (p+n)) :
      h (split p n y) = h (base p n y,0) + h (0,(split p n y).2) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
    rfl
  constructor
  · intro x y hxy
    obtain ⟨hu',hgh⟩ := Prod.mk.inj hxy
    obtain ⟨hg',hh'⟩ := Prod.mk.inj ((split c n).symm.injective hgh)
    have hb : base p n x = base p n y := hu.1 (Prod.ext hu' hg')
    rw [hadd,hadd y,hb] at hh'
    exact (split p n).injective (Prod.ext hb (hh.1 (add_left_cancel hh')))
  · rintro ⟨v,w⟩
    obtain ⟨x,hx⟩ := hu.2 (v,(split c n w).1)
    obtain ⟨z,hz⟩ := hh.2 ((split c n w).2 - h (x,0))
    obtain ⟨hu',hg'⟩ := Prod.mk.inj hx
    refine ⟨(split p n).symm (x,z),?_⟩
    have h₁ : base p n ((split p n).symm (x,z)) = x :=
      congrArg Prod.fst ((split p n).apply_symm_apply (x,z))
    dsimp only
    rw [hadd,h₁,ContinuousLinearEquiv.apply_symm_apply,hu',hg']
    change (v,(split c n).symm (((split c n) w).1, h (x,0) + h (0,z))) = _
    change h (0,z) = _ at hz
    rw [hz,add_comm (h (x,0)),sub_add_cancel,Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply]

theorem rank_at (L : C.Level c) (y : Vec (p+n)) (hy : y ∈ (A.sheet (C := C)).D) :
    Bijective (fderiv ℝ (fun z => (C.u (base p n z), A.joint L.G z)) y) := by
  have hb : base p n y ∈ C.D := by
    obtain ⟨x,hx,rfl⟩ := hy
    rwa [A.base_section]
  have hs : split p n y = (base p n y,A.eval (base p n y)) := by
    obtain ⟨x,_,rfl⟩ := hy
    rw [A.split_section,A.base_section]
  have hd : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hu := ((L.projection _ hb).differentiableAt hd).hasFDerivAt
  have hg := ((L.equations _ hb).differentiableAt hd).hasFDerivAt
  have hh := ((A.smooth (split p n y)).differentiableAt hd).hasFDerivAt
  have hbase := (base p n).hasFDerivAt (x := y)
  have hcomp := (hu.comp y hbase).prodMk ((split c n).symm.hasFDerivAt.comp y
    ((hg.comp y hbase).prodMk (hh.comp y (split p n).hasFDerivAt)))
  unfold joint
  simp only [comp_apply] at hcomp
  rw [hcomp.fderiv]
  apply triangular (fderiv ℝ C.u (base p n y)) (fderiv ℝ L.G (base p n y))
    (fderiv ℝ A.equations (split p n y))
  · have hr := L.rank _ hb
    rw [(hu.prodMk hg).fderiv] at hr
    exact hr
  · rw [hs]
    let x := base p n y
    have hm := (((A.smooth (x,A.eval x)).differentiableAt hd).hasFDerivAt.comp
      (A.eval x) ((hasFDerivAt_const x _).prodMk (hasFDerivAt_id _)))
    have hr := A.rank x
    simp only [comp_def, id] at hm
    rw [hm.fderiv] at hr
    exact hr

def level (L : C.Level c) : (A.sheet (C := C)).Level (c+n) where
  W := base p n ⁻¹' L.W
  G := A.joint L.G
  guards := L.guards.preimage (base p n).continuous
  component := A.component C.mem C.connected L.component
  projection := by
    rintro _ ⟨x,hx,rfl⟩
    refine ContDiffAt.comp (f := base p n) (g := C.u) _ ?_ (base p n).contDiff.contDiffAt
    rw [A.base_section]
    exact L.projection _ hx
  equations := by
    rintro _ ⟨x,hx,rfl⟩
    refine (split c n).symm.contDiff.contDiffAt.comp _ (ContDiffAt.prodMk
      (ContDiffAt.comp _ ?_ (base p n).contDiff.contDiffAt)
      ((A.smooth _).comp _ (split p n).contDiff.contDiffAt))
    rw [A.base_section]
    exact L.equations _ hx
  smooth _ _ := A.output.contDiff.contDiffAt
  rank := A.rank_at L

end Feasibility.BlockWitness.Wires
