import ExactPow
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ZMod.neg_one_pow_div_two_of_three_mod_four
  let proof := `Peanlib.ModCharPowExact.powDivThree
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let mut pending := clean.value.getUsedConstants.toList
  let mut seen : Array Name := #[]
  let mut pa := false
  while !pending.isEmpty do
    let c := pending.head!
    pending := pending.tail!
    if c == source then throwError "source theorem used as proof"
    if c == `Replay.exportedNegative then pa := true
    unless seen.contains c do
      seen := seen.push c
      if (`Peanlib.ModCharExact).isPrefixOf c || (`Peanlib.ModCharPowExact).isPrefixOf c then
        if let some (.thmInfo d) := env.find? c then pending := d.value.getUsedConstants.toList ++ pending
  unless pa do throwError "PA export missing"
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
#print axioms Peanlib.ModCharPowExact.powDivThree
