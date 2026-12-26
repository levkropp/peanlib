import FactorOrderExact
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.factorization_le_iff_dvd
  let proof := `Peanlib.NatFactorOrderExact.factorOrder
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let mut pending := clean.value.getUsedConstants.toList
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let c := pending.head!
    pending := pending.tail!
    if c == source then throwError "source theorem used as proof transitively"
    unless seen.contains c do
      seen := seen.insert c
      if let some decl := env.find? c then
        let more := decl.type.getUsedConstants.toList ++ ((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
        pending := more ++ pending
  for dependency in [`Replay.exportedNegative,`Replay.verified,`FactorCountReplay.exportedNegative,`FactorCountReplay.verified,`FactorSublistReplay.exportedNegative,`FactorSublistReplay.verified,`FactorSubpermReplay.exportedNegative,`FactorSubpermReplay.verified] do
    unless seen.contains dependency do throwError "actual PA component not used transitively: {dependency}"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact conversion"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFactorOrderExact.factorOrder
