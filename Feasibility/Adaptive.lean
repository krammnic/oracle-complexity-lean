import Feasibility.StreamPlan

/-! # Measurable adaptive access

A witness is a family of legal decision trees, with jointly measurable
actions on every possible transcript. Its evaluation and call count must
agree with the original code for *all* reply maps.
-/
noncomputable section
namespace Feasibility.Free
variable {T U X A Y Z : Type} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {allowed : X → Prop} {k : T → (X → A) → Y × ℕ}

def Adaptive (allowed : X → Prop) (k : T → (X → A) → Y × ℕ) : Prop :=
  ∃ p : T → Plan allowed A Y, Plan.Joint p ∧ ∀ t F, (p t).eval F = k t F

namespace Adaptive
theorem done (g : T → Y) (hg : Measurable g) :
    Adaptive allowed (fun t (_ : X → A) => (g t,0)) :=
  ⟨fun t => .leaf (g t), ⟨(hg.comp measurable_fst).prodMk (measurable_const (a := 0)),
    fun _ => measurable_const⟩,fun _ _ => rfl⟩

theorem one (q : T → X) (hq : Measurable q) (hl : ∀ t, allowed (q t)) (g : T → A → Y)
    (hg : Measurable (fun s : T × A => g s.1 s.2)) :
    Adaptive allowed (fun t F => (g t (F (q t)),1)) := by
  refine ⟨fun t => .ask (q t) (hl t) (fun a => .leaf (g t a)), ⟨?_,?_⟩,fun _ _ => rfl⟩
  · exact (hg.comp (measurable_fst.prodMk (measurable_snd.eval (a := 0)))).prodMk (measurable_const (a := 1))
  · rintro (_|i)
    · exact measurable_some (hq.comp measurable_fst)
    · exact measurable_const

theorem comp (hk : Adaptive allowed k) {f : U → T} (hf : Measurable f) :
    Adaptive allowed (fun u => k (f u)) := by
  obtain ⟨p,hp,he⟩ := hk
  exact ⟨_, hp.comp hf, fun u => he (f u)⟩

theorem congr (hk : Adaptive allowed k) {l : T → (X → A) → Y × ℕ}
    (he : ∀ t F, k t F = l t F) : Adaptive allowed l := by
  rwa [← show k = l from funext fun t => funext (he t)]

theorem bind (hk : Adaptive allowed k) (f : T → Y → (X → A) → Z × ℕ)
    (hf : Adaptive allowed (fun s : T × Y => f s.1 s.2)) :
    Adaptive allowed (fun t F =>
      let p := k t F
      let r := f t p.1 F
      (r.1,p.2+r.2)) := by
  obtain ⟨p,hp,he⟩ := hk
  obtain ⟨r,hr,hd⟩ := hf
  refine ⟨fun t => (p t).seq (fun y => r (t,y)), ⟨?_,?_⟩,?_⟩
  · simp only [Plan.feed_seq]
    have h := hr.result.comp ((measurable_fst.prodMk hp.result.fst).prodMk hp.remaining)
    exact h.fst.prodMk (hp.result.snd.add h.snd)
  · intro i
    simp only [Plan.query_seq]
    refine Measurable.ite (measurableSet_lt measurable_const hp.result.snd) (hp.queries i) ?_
    exact hr.atIndex (measurable_fst.prodMk hp.result.fst) hp.remaining
      (measurable_const.sub hp.result.snd)
  · intro t F
    simp only [Plan.eval_seq,he,hd]

theorem map (hk : Adaptive allowed k) (g : T → Y → Z)
    (hg : Measurable (fun s : T × Y => g s.1 s.2)) :
    Adaptive allowed (fun t F => ((g t (k t F).1),(k t F).2)) :=
  hk.bind (fun t y _ => (g t y,0)) (done _ hg)

theorem split (p : T → Prop) (hp : MeasurableSet {t | p t})
    (hy : Adaptive allowed (fun t : {t // p t} => k t.val))
    (hn : Adaptive allowed (fun t : {t // ¬p t} => k t.val)) : Adaptive allowed k := by
  classical
  obtain ⟨a,ha,ea⟩ := hy
  obtain ⟨b,hb,eb⟩ := hn
  let c := fun t => if h : p t then a ⟨t,h⟩ else b ⟨t,h⟩
  have branch {W : Type} [MeasurableSpace W] (v : Plan allowed A Y → (ℕ → A) → W)
      (hy' : Measurable (fun s : {t // p t} × (ℕ → A) => v (a s.1) s.2))
      (hn' : Measurable (fun s : {t // ¬p t} × (ℕ → A) => v (b s.1) s.2)) :
      Measurable (fun s : T × (ℕ → A) => v (c s.1) s.2) := by
    refine measurable_of_restrict_of_restrict_compl (hp.preimage measurable_fst) ?_ ?_
    · let u := fun s : {z : T × (ℕ → A) // p z.1} =>
        ((⟨s.val.1,s.property⟩ : {t // p t}), s.val.2)
      have hu : Measurable u :=
        measurable_subtype_coe.fst.subtype_mk.prodMk measurable_subtype_coe.snd
      have hm := hy'.comp hu
      change Measurable (fun s : {z : T × (ℕ → A) // p z.1} => v (c s.val.1) s.val.2)
      convert hm using 1
      funext s
      exact congrArg (fun w => v w s.val.2) (dif_pos s.property)
    · let u := fun s : {z : T × (ℕ → A) // ¬p z.1} =>
        ((⟨s.val.1,s.property⟩ : {t // ¬p t}), s.val.2)
      have hu : Measurable u :=
        measurable_subtype_coe.fst.subtype_mk.prodMk measurable_subtype_coe.snd
      have hm := hn'.comp hu
      change Measurable (fun s : {z : T × (ℕ → A) // ¬p z.1} => v (c s.val.1) s.val.2)
      convert hm using 1
      funext s
      exact congrArg (fun w => v w s.val.2) (dif_neg s.property)
  refine ⟨c,⟨branch Plan.feed ha.result hb.result,
    fun i => branch (fun w s => w.query s i) (ha.queries i) (hb.queries i)⟩,?_⟩
  intro t F
  unfold c
  split
  · exact ea _ F
  · exact eb _ F

theorem plan {g : (X → A) → Y × ℕ} (hg : Adaptive allowed (fun _ : Unit => g)) :
    ∃ t : Plan allowed A Y, Plan.Joint (fun _ : Unit => t) ∧ ∀ F, t.eval F = g F := by
  obtain ⟨p,hp,he⟩ := hg
  exact ⟨p (), hp.comp measurable_const, he ()⟩
end Adaptive
end Feasibility.Free
