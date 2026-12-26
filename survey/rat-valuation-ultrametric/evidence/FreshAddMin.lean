import ExactAddMin
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `padicValRat.min_le_padicValRat_add
  let proof := `Peanlib.RatValuation.addMinExact
  let some (.thmInfo raw) := env.find? source | throwError "missing source declaration"
  let some (.thmInfo clean) := env.find? proof | throwError "missing saved theorem"
  let some (.thmInfo graph) := env.find? `Peanlib.Structural.original | throwError "missing natural PA interpretation"
  unless graph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let some (.thmInfo leProof) := env.find? `Peanlib.RatValuation.addLEExact | throwError "missing verified additive comparison theorem"
  unless clean.value.getUsedConstants.contains `Peanlib.RatValuation.addLEExact do throwError "missing actual PA-derived additive theorem dependency"
  let some (.thmInfo addLower) := env.find? `Peanlib.RatValuation.valAddLower | throwError "missing primary additive PA theorem"
  let some (.thmInfo mulVal) := env.find? `Peanlib.RatValuation.valMul | throwError "missing auxiliary valuation multiplication"
  let some (.thmInfo mulGraph) := env.find? `Peanlib.Checked.ValMulBridge.original | throwError "missing auxiliary graph"
  let some (.thmInfo normCert) := env.find? `Peanlib.Checked.RatAddCert.arithmetic | throwError "missing rational addition normalization PA witness"
  unless leProof.value.getUsedConstants.contains `Peanlib.RatValuation.valAddLower && addLower.value.getUsedConstants.contains `Peanlib.Structural.original do throwError "missing primary PA proof dependency"
  unless mulVal.value.getUsedConstants.contains `Peanlib.Checked.ValMulBridge.original && mulGraph.value.getUsedConstants.contains `Peanlib.Checked.ValMul.exportedNegative do throwError "missing auxiliary natural multiplication PA proof dependency"
  unless normCert.value.getUsedConstants.contains `Peanlib.Checked.RatAddCert.verified do throwError "missing auxiliary rational normalization PA proof dependency"
  let some (.defnInfo cert) := env.find? `Peanlib.RatValuation.addCert | throwError "missing clean addition certificate alias"
  let some (.thmInfo scale) := env.find? `Peanlib.RatValuation.scaledVal | throwError "missing signed valuation scaling"
  unless clean.type.getUsedConstants.contains `Peanlib.RatValuation.addCert && cert.value.getUsedConstants.contains `Peanlib.Checked.RatAddCert.arithmetic do throwError "missing actual normalized type addition PA witness"
  unless leProof.value.getUsedConstants.contains `Peanlib.RatValuation.scaledVal && scale.value.getUsedConstants.contains `Peanlib.RatValuation.valMul do throwError "missing actual proof's valuation multiplication scaling witness"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact source type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.RatValuation.addMinExact
