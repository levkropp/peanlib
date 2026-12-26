import GroupedPort
import Lean.Util.CollectAxioms

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PythagoreanTriple.gcd_dvd
  let proof := `Peanlib.CheckedQuadPort.PythagoreanTriple_gcd_dvd
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let mut queue := #[proof]
  let mut visited : Std.HashSet Name := {}
  let mut exportReached := false
  while queue.size > 0 do
    let name := queue.back!
    queue := queue.pop
    if visited.contains name then continue
    visited := visited.insert name
    if name == source then throwError "original source is a transitive dependency"
    if name == `Replay.exportedNegative then exportReached := true
    if let some decl := env.find? name then
      queue := queue ++ decl.type.getUsedConstants
      if let some val := decl.value? (allowOpaque := true) then
        queue := queue ++ val.getUsedConstants
  unless exportReached do throwError "transitive checked PA export missing"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "direct negative PA export missing"
  logInfo m!"opaque-inclusive transitive dependency audit: source absent; PA export reached; visited {visited.size}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {rawDeps}"
  let checked := `Peanlib.CheckedQuadPort.checked_PythagoreanTriple_gcd_dvd
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PythagoreanTriple.normalize
  let proof := `Peanlib.CheckedQuadPort.PythagoreanTriple_normalize
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let mut queue := #[proof]
  let mut visited : Std.HashSet Name := {}
  let mut exportReached := false
  while queue.size > 0 do
    let name := queue.back!
    queue := queue.pop
    if visited.contains name then continue
    visited := visited.insert name
    if name == source then throwError "original source is a transitive dependency"
    if name == `Replay.exportedNegative then exportReached := true
    if let some decl := env.find? name then
      queue := queue ++ decl.type.getUsedConstants
      if let some val := decl.value? (allowOpaque := true) then
        queue := queue ++ val.getUsedConstants
  unless exportReached do throwError "transitive checked PA export missing"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "direct negative PA export missing"
  logInfo m!"opaque-inclusive transitive dependency audit: source absent; PA export reached; visited {visited.size}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {rawDeps}"
  let checked := `Peanlib.CheckedQuadPort.checked_PythagoreanTriple_normalize
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PythagoreanTriple.coprime_of_coprime
  let proof := `Peanlib.CheckedQuadPort.PythagoreanTriple_coprime_of_coprime
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let mut queue := #[proof]
  let mut visited : Std.HashSet Name := {}
  let mut exportReached := false
  while queue.size > 0 do
    let name := queue.back!
    queue := queue.pop
    if visited.contains name then continue
    visited := visited.insert name
    if name == source then throwError "original source is a transitive dependency"
    if name == `Replay.exportedNegative then exportReached := true
    if let some decl := env.find? name then
      queue := queue ++ decl.type.getUsedConstants
      if let some val := decl.value? (allowOpaque := true) then
        queue := queue ++ val.getUsedConstants
  unless exportReached do throwError "transitive checked PA export missing"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "direct negative PA export missing"
  logInfo m!"opaque-inclusive transitive dependency audit: source absent; PA export reached; visited {visited.size}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source type has axiom dependencies: {rawDeps}"
  let checked := `Peanlib.CheckedQuadPort.checked_PythagoreanTriple_coprime_of_coprime
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw source declaration has axioms"
  logInfo m!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}"
