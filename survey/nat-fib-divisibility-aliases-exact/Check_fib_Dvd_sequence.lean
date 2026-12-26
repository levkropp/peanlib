import FibDvdExact
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.isDvdSequence_fib
  let proof := `Peanlib.FibDvdExact.fibDvdSequence
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let mut pending := clean.value.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut pa := false
  while !pending.isEmpty do
    let c := pending.head!
    pending := pending.tail!
    if c == source then throwError "source theorem used as proof transitively"
    if c == `Replay.exportedNegative then pa := true
    unless seen.contains c do
      seen := seen.insert c
      if let some decl := env.find? c then
        let more := decl.type.getUsedConstants.toList ++ ((decl.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
        pending := more ++ pending
  unless pa && seen.contains `Replay.verified && seen.contains `StrongDvdReplay.exportedNegative && seen.contains `StrongDvdReplay.verified && seen.contains `LegacyFibTotalAux.Peanlib.Checked.fib_total.exportedNegative && seen.contains `LegacyFibTotalAux.Peanlib.Checked.fib_total.verified do throwError "PA export missing transitively"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact conversion"
  unless rawDeps.isEmpty do throwError "direct source unexpectedly has type axioms"
  addDecl (.thmDecl {name := `Peanlib.FibDvdExact.checked_fib_Dvd_sequence,levelParams := raw.levelParams,type := raw.type,value := proofExpr})
  let assignmentDeps ← collectAxioms `Peanlib.FibDvdExact.checked_fib_Dvd_sequence
  unless assignmentDeps.isEmpty do throwError "raw exact assignment has axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FibDvdExact.fibDvdSequence

#print axioms Peanlib.FibDvdExact.checked_fib_Dvd_sequence
