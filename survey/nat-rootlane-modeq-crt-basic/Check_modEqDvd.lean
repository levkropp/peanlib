import RawModEqDvd
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.modEq_iff_dvd
  let proof := `Peanlib.RootNatModEq.raw_modEqDvd
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let mut pending := clean.value.getUsedConstants.toList
  let mut seen : Array Name := #[]
  let mut paOne := false
  while !pending.isEmpty do
    let c := pending.head!
    pending := pending.tail!
    if c == source then throwError "source theorem used as proof"
    if c == `Replay_modeq_auto_0c884883ada34103.exportedNegative then paOne := true
    unless seen.contains c do
      seen := seen.push c
      if (`Peanlib.RootNatModEq).isPrefixOf c || (`Peanlib.SignedCongr).isPrefixOf c || (`Peanlib.SignedMagnitude).isPrefixOf c then
        if let some (.thmInfo d) := env.find? c then pending := d.value.getUsedConstants.toList ++ pending
  unless paOne do throwError "PA export required"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless clean.value.getUsedConstants.contains `Peanlib.RootNatModEq.modEqDvd do throwError "PA view absent from raw theorem"
  unless rawDeps.isEmpty do throwError "unexpected raw source type dependencies"
  addDecl (.thmDecl {name := `Peanlib.RootNatModEq.checked_modEqDvd, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  let deps2 ← collectAxioms `Peanlib.RootNatModEq.checked_modEqDvd
  unless deps2.isEmpty do throwError "raw assignment not axiom free"
#print axioms Peanlib.RootNatModEq.raw_modEqDvd
#print axioms Peanlib.RootNatModEq.checked_modEqDvd
