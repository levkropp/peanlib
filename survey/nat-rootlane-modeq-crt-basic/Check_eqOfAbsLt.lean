import RootNatModEq
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.ModEq.eq_of_abs_lt
  let proof := `Peanlib.RootNatModEq.eqOfAbsLt
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let mut pending := clean.value.getUsedConstants.toList
  let mut seen : Array Name := #[]
  let mut paOne := false
  let mut paTwo := false
  while !pending.isEmpty do
    let c := pending.head!
    pending := pending.tail!
    if c == source then throwError "source theorem used as proof"
    if c == `Replay_modeq_auto_0c884883ada34103.exportedNegative then paOne := true
    if c == `Replay_absdvd_auto_60a3985c7f624beb.exportedNegative then paTwo := true
    unless seen.contains c do
      seen := seen.push c
      if (`Peanlib.RootNatModEq).isPrefixOf c || (`Peanlib.SignedCongr).isPrefixOf c || (`Peanlib.SignedMagnitude).isPrefixOf c then
        if let some (.thmInfo d) := env.find? c then pending := d.value.getUsedConstants.toList ++ pending
  unless paOne && paTwo do throwError "both independent PA exports required"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.RootNatModEq.eqOfAbsLt
