import GroupedPort
import Lean.Util.CollectAxioms

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PythagoreanTriple.mul_isClassified
  let proof := `Peanlib.CheckedQuadPort.PythagoreanTriple_mul_isClassified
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
  unless rawDeps == #[`propext] do throwError "unexpected raw source dependency: {rawDeps}"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PythagoreanTriple.isClassified_of_isPrimitiveClassified
  let proof := `Peanlib.CheckedQuadPort.PythagoreanTriple_isClassified_of_isPrimitiveClassified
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
  unless rawDeps == #[`propext] do throwError "unexpected raw source dependency: {rawDeps}"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PythagoreanTriple.isClassified_of_normalize_isPrimitiveClassified
  let proof := `Peanlib.CheckedQuadPort.PythagoreanTriple_isClassified_of_normalize_isPrimitiveClassified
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
  unless rawDeps == #[`propext,`Classical.choice,`Quot.sound] do throwError "unexpected raw source dependency: {rawDeps}"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PythagoreanTriple.isPrimitiveClassified_of_coprime_of_zero_left
  let proof := `Peanlib.CheckedQuadPort.PythagoreanTriple_isPrimitiveClassified_of_coprime_of_zero_left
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
  unless rawDeps == #[`propext] do throwError "unexpected raw source dependency: {rawDeps}"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"
