import FourSquaresLagrangeExact
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.Prime.sum_four_squares
  let proof := `Peanlib.FourSquaresLagrangeExact.exact_prime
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
    if n == `Peanlib.FourSquaresLagrangeFormal.exportedNegative then exportReached := true
    if let some d := env.find? n then
      queue := queue ++ d.type.getUsedConstants
      if let some v := d.value? (allowOpaque := true) then
        queue := queue ++ v.getUsedConstants
  unless exportReached do throwError "actual PA export absent"
  for e in #[`Replay.paProof,`FourSquaresInitialLinked.paProof,`FourSquaresHalfLinked.paProof,`FourSquaresCenteredLinked.paProof,`FourSquaresOddLinked.paProof,`Peanlib.FourSquaresOddFormal.fullDerivation,`FourSquaresLagrangeLinked.paProof,`Peanlib.FourSquaresLagrangeFormal.fullDerivation] do
    unless visited.contains e do throwError "missing actual formal PA dependency {e}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original exact type conversion failed"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "raw typed assignment failed"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}; opaque-inclusive source absent; PA export reached; visited {visited.size}"
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.sum_four_squares
  let proof := `Peanlib.FourSquaresLagrangeExact.exact_all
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
    if n == `Peanlib.FourSquaresLagrangeFormal.exportedNegative then exportReached := true
    if let some d := env.find? n then
      queue := queue ++ d.type.getUsedConstants
      if let some v := d.value? (allowOpaque := true) then
        queue := queue ++ v.getUsedConstants
  unless exportReached do throwError "actual PA export absent"
  for e in #[`Replay.paProof,`FourSquaresInitialLinked.paProof,`FourSquaresHalfLinked.paProof,`FourSquaresCenteredLinked.paProof,`FourSquaresOddLinked.paProof,`Peanlib.FourSquaresOddFormal.fullDerivation,`FourSquaresLagrangeLinked.paProof,`Peanlib.FourSquaresLagrangeFormal.fullDerivation] do
    unless visited.contains e do throwError "missing actual formal PA dependency {e}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axioms"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "original exact type conversion failed"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "raw typed assignment failed"
  logInfo m!"normalized exact zero-axiom: {source}; raw source type dependencies: {rawDeps}; opaque-inclusive source absent; PA export reached; visited {visited.size}"
