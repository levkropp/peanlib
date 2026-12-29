import GroupPowerBasicDraft
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @inv_pow
#check @Peanlib.CloudGroupPowerBasic.invNatPower
#print axioms Peanlib.CloudGroupPowerBasic.invNatPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `inv_pow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @one_zpow
#check @Peanlib.CloudGroupPowerBasic.oneSignedPower
#print axioms Peanlib.CloudGroupPowerBasic.oneSignedPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `one_zpow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_neg
#check @Peanlib.CloudGroupPowerBasic.negSignedPower
#print axioms Peanlib.CloudGroupPowerBasic.negSignedPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_neg | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @inv_zpow
#check @Peanlib.CloudGroupPowerBasic.inverseSignedPower
#print axioms Peanlib.CloudGroupPowerBasic.inverseSignedPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `inv_zpow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @one_div_pow
#check @Peanlib.CloudGroupPowerBasic.oneDivNatPower
#print axioms Peanlib.CloudGroupPowerBasic.oneDivNatPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `one_div_pow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @one_div_zpow
#check @Peanlib.CloudGroupPowerBasic.oneDivSignedPower
#print axioms Peanlib.CloudGroupPowerBasic.oneDivSignedPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `one_div_zpow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_mul
#check @Peanlib.CloudGroupPowerBasic.signedMulPower
#print axioms Peanlib.CloudGroupPowerBasic.signedMulPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_mul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_mul'
#check @Peanlib.CloudGroupPowerBasic.signedMulPowerRev
#print axioms Peanlib.CloudGroupPowerBasic.signedMulPowerRev
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_mul' | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_comm
#check @Peanlib.CloudGroupPowerBasic.signedPowerComm
#print axioms Peanlib.CloudGroupPowerBasic.signedPowerComm
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_comm | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @mul_zpow
#check @Peanlib.CloudGroupPowerBasic.signedProductPower
#print axioms Peanlib.CloudGroupPowerBasic.signedProductPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `mul_zpow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @div_pow
#check @Peanlib.CloudGroupPowerBasic.natQuotientPower
#print axioms Peanlib.CloudGroupPowerBasic.natQuotientPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `div_pow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @div_zpow
#check @Peanlib.CloudGroupPowerBasic.signedQuotientPower
#print axioms Peanlib.CloudGroupPowerBasic.signedQuotientPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `div_zpow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
