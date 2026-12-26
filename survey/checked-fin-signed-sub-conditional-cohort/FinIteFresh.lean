import FinIteExtra
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.intCast_val_sub_eq_sub_add_ite
  let proof := `Peanlib.FinIteExtra.exactSub
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let mut queue := #[proof]
  let mut visited : Std.HashSet Name := {}
  let mut exportReached := false
  while queue.size > 0 do
    let n := queue.back!
    queue := queue.pop
    if visited.contains n then continue
    visited := visited.insert n
    if n == source then throwError "original source transitively used"
    if n == `Replay_divext_auto_8023228f2c6e6f69.exportedNegative then exportReached := true
    if let some d := env.find? n then
      queue := queue ++ d.type.getUsedConstants
      if let some v := d.value? (allowOpaque := true) then
        queue := queue ++ v.getUsedConstants
  unless exportReached do throwError "actual PA export absent"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original exact type conversion failed"

  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {rawDeps}"
  let checked := `Peanlib.FinIteExtra.checkedExactSub
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}; opaque-inclusive source absent; PA export reached; visited {visited.size}"
