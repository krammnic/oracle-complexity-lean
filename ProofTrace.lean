import Feasibility.HistoryLip
import Feasibility.HistorySmooth
import Feasibility.HistorySep
import Feasibility.MeasureReplay
import Feasibility.HighPrecision
import Lean.Util.CollectAxioms

/-!
# Check the measurable minimax and high-precision proofs

This optional check reads the actual constants used by the selected
declarations. It fails if a listed proof becomes disconnected from
the corresponding endpoint. The separate Audit.lean checks axioms
across the entire project.
-/
open Lean in
run_cmd do
  let env ← getEnv
  for goal in #[`Feasibility.Survivors.Trial.PartialOp.joint,
      `Feasibility.Survivors.Trial.PartialOp.high_precision] do
    let (_, s) := ((CollectAxioms.collect goal).run env).run {}
    logInfo m!"{goal}"
    for a in s.axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected axiom {a}"
    logInfo m!"Transitive axioms {s.axioms}"
    let trace : Array Name := #[
      `Feasibility.Survivors.Trial.PartialOp.recognized,
      `Feasibility.Survivors.Trial.WordMachine.paths,
      `Feasibility.Survivors.Trial.ScaleBox.realize,
      `Feasibility.Survivors.Trial.replay_iff,
      `Feasibility.Survivors.Trial.Raw.pipeline_maps,
      `Feasibility.Survivors.Trial.assembled_bound,
      `Feasibility.Survivors.Trial.scaled_runs,
      `Feasibility.Survivors.CircuitRuns.reduction,
      `Feasibility.Gate.Graph.lift,
      `Feasibility.Gate.Circuit.lift,
      `Feasibility.Gate.Branch.select,
      `Feasibility.Gate.compact_score,
      `Feasibility.Gate.Template.bounded,
      `Feasibility.BlockWitness.criticalTilts_null,
      `Feasibility.BlockWitness.KKTTrial.lifted,
      `Feasibility.BlockWitness.TrialLift.realize,
      `Feasibility.BlockWitness.Recipe.degree,
      `Feasibility.BlockWitness.System.covering,
      `Feasibility.Grid.uniform,
      `Feasibility.Grid.perturb,
      `Feasibility.Grid.approx,
      `Feasibility.Grid.cell_count,
      `Feasibility.Grid.root_bound,
      `Feasibility.BlockWitness.Cube.finite_regime,
      `Feasibility.Survivors.hard_blocks,
      `Feasibility.FixedReplay.terminating_cost]
    let wanted := if goal == `Feasibility.Survivors.Trial.PartialOp.high_precision then
      trace.push `Feasibility.Survivors.positive_calls
    else trace
    for n in wanted do
      unless s.visited.contains n do
        throwError "{goal} has no dependency on {n}"
    logInfo m!"Verified all {wanted.size} selected dependencies."

/- Follow each full-domain statement through the selector, the history
witness and the original lower bound. Check the Borel lifting separately. -/
open Lean in
run_cmd do
  let env ← getEnv
  let common : Array Name := #[
    `Feasibility.Free.Data.candidate_good, `Feasibility.Free.Data.exists_candidate,
    `Feasibility.Free.Data.Observable.pick, `Feasibility.Free.Data.Observable.insert,
    `Feasibility.Free.Plan.query_prefix, `Feasibility.Free.Plan.Joint.action,
    `Feasibility.Free.Plan.Joint.eval, `Feasibility.Free.Adaptive.bind,
    `Feasibility.MeasurableQuery.certify, `Feasibility.History.halt_tree,
    `Feasibility.History.compare]
  let opt := common.push `Feasibility.History.toPolicy
  let lip := opt.push `Feasibility.History.lipClass.of_admissible
  let grad := opt.push `Feasibility.History.smoothClass.of_smooth
  let mach : Array Name := #[
    `Feasibility.FixedReplay.measurable_replay,
    `Feasibility.Survivors.hard_blocks,
    `Feasibility.BlockWitness.System.covering, `Feasibility.Grid.cell_count]
  let jobs : Array (Name × Array Name) := #[
    (`Feasibility.History.separation, common ++ #[
      `Feasibility.History.Halt.wins, `Feasibility.MeasurableQuery.separation,
      `Feasibility.Theorem24.separation]),
    (`Feasibility.History.lipschitz, lip ++ #[
      `Feasibility.MeasurableQuery.lipschitz, `Feasibility.Theorem24.lipschitz]),
    (`Feasibility.History.lipschitz_strong, lip ++ #[
      `Feasibility.MeasurableQuery.lipschitz_strong, `Feasibility.Theorem24.lipschitz_strong]),
    (`Feasibility.History.smooth, grad ++ #[
      `Feasibility.MeasurableQuery.smooth, `Feasibility.Theorem24.smooth]),
    (`Feasibility.History.smooth_strong, grad ++ #[
      `Feasibility.Free.Lift.acceleration_adaptive, `Feasibility.MeasurableQuery.smooth_strong,
      `Feasibility.Theorem24.smooth_strong]),
    (`Feasibility.Survivors.Trial.PartialOp.borel_joint,
      mach.push `Feasibility.Survivors.Trial.PartialOp.joint),
    (`Feasibility.Survivors.Trial.PartialOp.borel_high_precision,
      mach.push `Feasibility.Survivors.Trial.PartialOp.high_precision)]
  for (goal, wanted) in jobs do
    let (_, s) := ((CollectAxioms.collect goal).run env).run {}
    for a in s.axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected axiom {a}"
    for n in wanted do
      unless s.visited.contains n do
        throwError "{goal} has no dependency on {n}"
    logInfo m!"{goal}: checked {wanted.size} selected dependencies and the axiom set."

/- Cross-check the ordinary smooth constants and the meaning of the call count. -/
open Feasibility MeasureTheory
open Feasibility.History

example {n : ℕ} {D L ε : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hn : 0 < n) (hD : 0 ≤ D) (hL : 0 ≤ L) (he : 0 < ε) :
    let S := budgets ν (fun _ => True) (smoothClass n 0 L D ε)
    let B := 1 + (n : ℝ) * Real.log (1 + D * Real.sqrt (L/ε) / n)
    S.Nonempty ∧ B/10^12 ≤ 1 + sInf S ∧ 1 + sInf S ≤ 201*(10^23+1)*B := by
  have hh := History.smooth ν hn hD hL he
  unfold Minimax.matchesRate Query.upper Free.factor Free.C Free.gain Profile.cost at hh
  norm_num at hh ⊢
  exact hh

example {X A Y : Type} {F : X → A} {p : List A → X ⊕ Y} {l : List A}
    {y z : Y} {k m : ℕ} (a : Halt F p l y k) (b : Halt F p l z m) :
    y = z ∧ k = m := by
  induction a generalizing z m with
  | output act =>
    cases b with
    | output act' => exact ⟨Sum.inr.inj (act.symm.trans act'), rfl⟩
    | query act' _ => simp [act] at act'
  | query act _ ih =>
    cases b with
    | output act' => simp [act] at act'
    | query act' next =>
      have he := Sum.inl.inj (act.symm.trans act')
      subst_vars
      exact ⟨(ih next).1,congrArg (· + 1) (ih next).2⟩
