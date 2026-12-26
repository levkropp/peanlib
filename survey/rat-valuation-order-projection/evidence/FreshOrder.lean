import ExactOrder
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `padicValRat.padicValRat_le_padicValRat_iff
  let proof := `Peanlib.RatValuation.orderExact
  let some (.thmInfo raw) := env.find? source | throwError "missing source declaration"
  let some (.thmInfo clean) := env.find? proof | throwError "missing saved theorem"
  let some (.thmInfo graph) := env.find? `Peanlib.Structural.original | throwError "missing natural PA interpretation"
  unless graph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let some (.thmInfo valDvd) := env.find? `Peanlib.RatValuation.valDvd | throwError "missing checked divisibility theorem"
  let some (.thmInfo dvdGraph) := env.find? `Peanlib.Checked.ValDvdBridge.original | throwError "missing auxiliary PA divisibility graph"
  unless clean.value.getUsedConstants.contains `Peanlib.RatValuation.valDvd && valDvd.value.getUsedConstants.contains `Peanlib.Checked.ValDvdBridge.original && dvdGraph.value.getUsedConstants.contains `Peanlib.Checked.ValDvd.exportedNegative do throwError "missing auxiliary PA proof dependency"
  unless clean.value.getUsedConstants.contains `Peanlib.Structural.original do throwError "PA proof dependency missing"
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
#print axioms Peanlib.RatValuation.orderExact
