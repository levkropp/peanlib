import LucasLehmerNecessityExact
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 512000000
set_option maxRecDepth 32768
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `lucas_lehmer_necessity
  let proof := `Peanlib.LucasLehmerNecessityExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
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
  for dependency in [`Peanlib.LucasLehmerNecessityExact.certifiedLaw,
       `Peanlib.LucasLehmerNecessityFormal.exportedNegative,`Peanlib.LucasLehmerNecessityFormal.fullDerivation,
       `Replay.paProof,`LLNecGeneralLinked.paProof,`LLNecPowerRelationsLinked.paProof,`LLNecShapesLinked.paProof,`LLNecEulerLinked.paProof,`LLNecBinomialLinked.paProof,`LLNecFrobeniusLinked.paProof,`LLNecTraceBridgeLinked.paProof,`LLNecOldPowerLinked.paProof,`LLNecOldLucasLinked.paProof,`LLNecTerminalLinked.paProof,`Peanlib.QuadraticLinks.fullDerivation,`Peanlib.QRLinks.fullDerivation,`Peanlib.QRTwoLinks.fullDerivation,
       `LLNativePriorLinked.exportedNegative,`LLNativePriorLinked.verified] do
    unless seen.contains dependency do throwError "actual closed PA or native prior component missing transitively: {dependency}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion of whole actual source"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.LucasLehmerNecessityExact.exact

