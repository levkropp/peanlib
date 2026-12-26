import QuadraticExact
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.euler_criterion
  let proof := `Peanlib.QuadraticExact.exact_criterion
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
    if name == `Peanlib.QuadraticLinks.exportedNegative then exportReached := true
    if let some decl := env.find? name then
      queue := queue ++ decl.type.getUsedConstants
      if let some val := decl.value? (allowOpaque := true) then
        queue := queue ++ val.getUsedConstants
  unless exportReached do throwError "transitive checked PA export missing"
  for e in #[`Replay.paProof,`QuadraticCutProductLinked.paProof,`QuadraticCutCountLinked.paProof,`QuadraticInvariantLinked.paProof,`QuadraticSquareLinked.paProof,`QuadraticNonsquareLinked.paProof,`QuadraticEulerLinked.paProof,`QuadraticWilsonLinked.paProof,`Peanlib.QuadraticLinks.fullDerivation] do
    unless visited.contains e do throwError "missing independently checked PA component {e}"
  unless clean.value.getUsedConstants.contains `Peanlib.QuadraticLinks.exportedNegative do throwError "direct negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps:=rawDeps.push ax
  unless rawDeps == #[`propext,`Quot.sound,`Classical.choice] do throwError "unexpected raw source dependency: {rawDeps}"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"opaque-inclusive transitive dependency audit: source absent; PA export reached; visited {visited.size}"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.pow_div_two_eq_neg_one_or_one
  let proof := `Peanlib.QuadraticExact.exact_dichotomy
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
    if name == `Peanlib.QuadraticLinks.exportedNegative then exportReached := true
    if let some decl := env.find? name then
      queue := queue ++ decl.type.getUsedConstants
      if let some val := decl.value? (allowOpaque := true) then
        queue := queue ++ val.getUsedConstants
  unless exportReached do throwError "transitive checked PA export missing"
  for e in #[`Replay.paProof,`QuadraticCutProductLinked.paProof,`QuadraticCutCountLinked.paProof,`QuadraticInvariantLinked.paProof,`QuadraticSquareLinked.paProof,`QuadraticNonsquareLinked.paProof,`QuadraticEulerLinked.paProof,`QuadraticWilsonLinked.paProof,`Peanlib.QuadraticLinks.fullDerivation] do
    unless visited.contains e do throwError "missing independently checked PA component {e}"
  unless clean.value.getUsedConstants.contains `Peanlib.QuadraticLinks.exportedNegative do throwError "direct negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps:=rawDeps.push ax
  unless rawDeps == #[`propext,`Quot.sound,`Classical.choice] do throwError "unexpected raw source dependency: {rawDeps}"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"opaque-inclusive transitive dependency audit: source absent; PA export reached; visited {visited.size}"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.euler_criterion_units
  let proof := `Peanlib.QuadraticExact.exact_units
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
    if name == `Peanlib.QuadraticLinks.exportedNegative then exportReached := true
    if let some decl := env.find? name then
      queue := queue ++ decl.type.getUsedConstants
      if let some val := decl.value? (allowOpaque := true) then
        queue := queue ++ val.getUsedConstants
  unless exportReached do throwError "transitive checked PA export missing"
  for e in #[`Replay.paProof,`QuadraticCutProductLinked.paProof,`QuadraticCutCountLinked.paProof,`QuadraticInvariantLinked.paProof,`QuadraticSquareLinked.paProof,`QuadraticNonsquareLinked.paProof,`QuadraticEulerLinked.paProof,`QuadraticWilsonLinked.paProof,`Peanlib.QuadraticLinks.fullDerivation] do
    unless visited.contains e do throwError "missing independently checked PA component {e}"
  unless clean.value.getUsedConstants.contains `Peanlib.QuadraticLinks.exportedNegative do throwError "direct negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps:=rawDeps.push ax
  unless rawDeps == #[`propext,`Quot.sound,`Classical.choice] do throwError "unexpected raw source dependency: {rawDeps}"
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel typed raw assignment rejected"
  logInfo m!"opaque-inclusive transitive dependency audit: source absent; PA export reached; visited {visited.size}"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"
