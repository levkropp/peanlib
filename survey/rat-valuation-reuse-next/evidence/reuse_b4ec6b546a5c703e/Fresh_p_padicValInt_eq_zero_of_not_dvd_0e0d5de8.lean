import Exact_p_padicValInt_eq_zero_of_not_dvd_0e0d5de8
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `padicValInt.eq_zero_of_not_dvd
  let proof := `Peanlib.RatValuation.p_padicValInt_eq_zero_of_not_dvd_0e0d5de8
  let some (.thmInfo raw) := env.find? source | throwError "missing source declaration"
  let some (.thmInfo clean) := env.find? proof | throwError "missing saved theorem"
  let some (.thmInfo graph) := env.find? `Peanlib.Structural.original | throwError "missing natural PA interpretation"
  unless graph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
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
#print axioms Peanlib.RatValuation.p_padicValInt_eq_zero_of_not_dvd_0e0d5de8
