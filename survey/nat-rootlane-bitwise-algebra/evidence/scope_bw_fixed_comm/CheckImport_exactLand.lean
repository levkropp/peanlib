import FixedComm
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.land_comm
  let proof := `Peanlib.BitwiseFixedComm.exactLand
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let some (.thmInfo graph) := env.find? `Peanlib.BitwiseFixedComm.commNative | throwError "PA truth graph missing"
  unless graph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  unless proof == `Peanlib.BitwiseFixedComm.commNative || clean.value.getUsedConstants.contains `Peanlib.BitwiseFixedComm.commNative do throwError "PA truth graph absent in exact proof"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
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
#print axioms Peanlib.BitwiseFixedComm.exactLand
