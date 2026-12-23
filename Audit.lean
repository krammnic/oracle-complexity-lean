import Feasibility
import Lean.Util.CollectAxioms

/- Check every theorem declared in these modules, including generated ones.
   Collect the transitive closure once, so shared dependencies are visited once. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (Name.isPrefixOf `Feasibility mod) do continue
    if let .axiomInfo _ := ci then
      unless n.isInternal do throwError "Unexpected user axiom {n}"
    if let .thmInfo _ := ci then names := names.push n
  if names.isEmpty then throwError "No theorems imported"
  let action : CollectAxioms.M Unit := do
    for n in names do CollectAxioms.collect n
  let (_, s) := (action.run env).run {}
  for a in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"Checked {names.size} imported theorem declarations (including generated declarations)."
  logInfo m!"Transitive axiom set: {s.axioms}"
