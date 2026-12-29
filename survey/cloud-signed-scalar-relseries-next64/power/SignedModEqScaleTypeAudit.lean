import SignedModEqScalePort
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @AddCommGroup.ModEq.of_zsmul
#check @Peanlib.CloudSignedModEqScale.signedOfScale
#print axioms Peanlib.CloudSignedModEqScale.signedOfScale
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `AddCommGroup.ModEq.of_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @AddCommGroup.ModEq.zsmul
#check @Peanlib.CloudSignedModEqScale.signedScale
#print axioms Peanlib.CloudSignedModEqScale.signedScale
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `AddCommGroup.ModEq.zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @AddCommGroup.zsmul_modEq_zsmul
#check @Peanlib.CloudSignedModEqScale.signedScaleCancel
#print axioms Peanlib.CloudSignedModEqScale.signedScaleCancel
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `AddCommGroup.zsmul_modEq_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @AddCommGroup.ModEq.zsmul_cancel
#check @Peanlib.CloudSignedModEqScale.signedScaleCancelForward
#print axioms Peanlib.CloudSignedModEqScale.signedScaleCancelForward
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `AddCommGroup.ModEq.zsmul_cancel | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
