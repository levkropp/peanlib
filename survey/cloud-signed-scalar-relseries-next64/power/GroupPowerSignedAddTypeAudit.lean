import GroupPowerSignedAddPort
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @pow_sub
#check @Peanlib.CloudGroupPowerSignedAdd.powSubNat
#print axioms Peanlib.CloudGroupPowerSignedAdd.powSubNat
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `pow_sub | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @inv_pow_sub
#check @Peanlib.CloudGroupPowerSignedAdd.invPowSubNat
#print axioms Peanlib.CloudGroupPowerSignedAdd.invPowSubNat
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `inv_pow_sub | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_add
#check @Peanlib.CloudGroupPowerSignedAdd.signedAddPower
#print axioms Peanlib.CloudGroupPowerSignedAdd.signedAddPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_add | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_sub
#check @Peanlib.CloudGroupPowerSignedAdd.signedSubPower
#print axioms Peanlib.CloudGroupPowerSignedAdd.signedSubPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_sub | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_add_one
#check @Peanlib.CloudGroupPowerSignedAdd.signedAddOne
#print axioms Peanlib.CloudGroupPowerSignedAdd.signedAddOne
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_add_one | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_one_add
#check @Peanlib.CloudGroupPowerSignedAdd.signedOneAdd
#print axioms Peanlib.CloudGroupPowerSignedAdd.signedOneAdd
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_one_add | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_mul_comm
#check @Peanlib.CloudGroupPowerSignedAdd.signedMulComm
#print axioms Peanlib.CloudGroupPowerSignedAdd.signedMulComm
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_mul_comm | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @mul_zpow_self
#check @Peanlib.CloudGroupPowerSignedAdd.mulZpowSelf
#print axioms Peanlib.CloudGroupPowerSignedAdd.mulZpowSelf
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `mul_zpow_self | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @mul_self_zpow
#check @Peanlib.CloudGroupPowerSignedAdd.mulSelfZpow
#print axioms Peanlib.CloudGroupPowerSignedAdd.mulSelfZpow
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `mul_self_zpow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_sub_one
#check @Peanlib.CloudGroupPowerSignedAdd.signedSubOne
#print axioms Peanlib.CloudGroupPowerSignedAdd.signedSubOne
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_sub_one | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_natCast_sub_natCast
#check @Peanlib.CloudGroupPowerSignedAdd.castSubPower
#print axioms Peanlib.CloudGroupPowerSignedAdd.castSubPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_natCast_sub_natCast | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_natCast_sub_one
#check @Peanlib.CloudGroupPowerSignedAdd.castSubOne
#print axioms Peanlib.CloudGroupPowerSignedAdd.castSubOne
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_natCast_sub_one | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_one_sub_natCast
#check @Peanlib.CloudGroupPowerSignedAdd.oneSubCast
#print axioms Peanlib.CloudGroupPowerSignedAdd.oneSubCast
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_one_sub_natCast | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
