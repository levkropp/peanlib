import GroupPowerFiniteTail
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @pow_natAbs_eq_one
#check @Peanlib.CloudGroupPowerFiniteTail.natAbsPowerOne
#print axioms Peanlib.CloudGroupPowerFiniteTail.natAbsPowerOne
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `pow_natAbs_eq_one | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @mul_zpow_mul
#check @Peanlib.CloudGroupPowerFiniteTail.rotateSignedPower
#print axioms Peanlib.CloudGroupPowerFiniteTail.rotateSignedPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `mul_zpow_mul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_induction_left
#check @Peanlib.CloudGroupPowerFiniteTail.signedInductionLeft
#print axioms Peanlib.CloudGroupPowerFiniteTail.signedInductionLeft
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_induction_left | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_induction_right
#check @Peanlib.CloudGroupPowerFiniteTail.signedInductionRight
#print axioms Peanlib.CloudGroupPowerFiniteTail.signedInductionRight
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_induction_right | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @natAbs_nsmul_eq_zero
#check @Peanlib.CloudGroupPowerFiniteTail.natAbsScalarZero
#print axioms Peanlib.CloudGroupPowerFiniteTail.natAbsScalarZero
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `natAbs_nsmul_eq_zero | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @add_zsmul_add
#check @Peanlib.CloudGroupPowerFiniteTail.rotateSignedScalar
#print axioms Peanlib.CloudGroupPowerFiniteTail.rotateSignedScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `add_zsmul_add | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zsmul_induction_left
#check @Peanlib.CloudGroupPowerFiniteTail.signedScalarInductionLeft
#print axioms Peanlib.CloudGroupPowerFiniteTail.signedScalarInductionLeft
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zsmul_induction_left | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zsmul_induction_right
#check @Peanlib.CloudGroupPowerFiniteTail.signedScalarInductionRight
#print axioms Peanlib.CloudGroupPowerFiniteTail.signedScalarInductionRight
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zsmul_induction_right | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
