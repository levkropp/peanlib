import SignedModEqCasesPort
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @AddCommGroup.modEq_nsmul_cases
#check @Peanlib.CloudSignedModEqCases.naturalModulusCases
#print axioms Peanlib.CloudSignedModEqCases.naturalModulusCases
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `AddCommGroup.modEq_nsmul_cases | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @AddCommGroup.ModEq.nsmul_cases
#check @Peanlib.CloudSignedModEqCases.naturalModulusCasesForward
#print axioms Peanlib.CloudSignedModEqCases.naturalModulusCasesForward
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `AddCommGroup.ModEq.nsmul_cases | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
