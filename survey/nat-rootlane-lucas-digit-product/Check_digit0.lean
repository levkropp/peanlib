import Exact
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Choose.choose_modEq_choose_mul_prod_range_choose
  let proof := `Peanlib.LucasDigitExact.generalInt
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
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
  unless pa do throwError "PA anchor export missing transitively"
  for required in [`Replay.paProof, `LucasDigitLinked.paProof, `Peanlib.LucasDigitFormal.fullDerivation, `Peanlib.LucasDigitFormal.exportedNegative] do
    unless seen.contains required do throwError "actual composed PA formal theorem missing transitively"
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
#print axioms Peanlib.LucasDigitExact.generalInt
