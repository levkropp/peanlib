import GroupPowerAdditiveDual
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @neg_zsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.negZScalar
#print axioms Peanlib.CloudGroupPowerAdditiveDual.negZScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `neg_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zsmul_neg
#check @Peanlib.CloudGroupPowerAdditiveDual.zScalarNeg
#print axioms Peanlib.CloudGroupPowerAdditiveDual.zScalarNeg
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zsmul_neg | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @neg_nsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.nScalarNeg
#print axioms Peanlib.CloudGroupPowerAdditiveDual.nScalarNeg
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `neg_nsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @mul_zsmul'
#check @Peanlib.CloudGroupPowerAdditiveDual.zScalarMul
#print axioms Peanlib.CloudGroupPowerAdditiveDual.zScalarMul
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `mul_zsmul' | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @mul_zsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.zScalarMulRev
#print axioms Peanlib.CloudGroupPowerAdditiveDual.zScalarMulRev
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `mul_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zsmul_comm
#check @Peanlib.CloudGroupPowerAdditiveDual.zScalarComm
#print axioms Peanlib.CloudGroupPowerAdditiveDual.zScalarComm
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zsmul_comm | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @add_zsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.addZScalar
#print axioms Peanlib.CloudGroupPowerAdditiveDual.addZScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `add_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @sub_zsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.subZScalar
#print axioms Peanlib.CloudGroupPowerAdditiveDual.subZScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `sub_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @add_one_zsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.addOneZScalar
#print axioms Peanlib.CloudGroupPowerAdditiveDual.addOneZScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `add_one_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @one_add_zsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.oneAddZScalar
#print axioms Peanlib.CloudGroupPowerAdditiveDual.oneAddZScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `one_add_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @sub_one_zsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.subOneZScalar
#print axioms Peanlib.CloudGroupPowerAdditiveDual.subOneZScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `sub_one_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @sub_nsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.subNScalar
#print axioms Peanlib.CloudGroupPowerAdditiveDual.subNScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `sub_nsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @sub_nsmul_neg
#check @Peanlib.CloudGroupPowerAdditiveDual.subNScalarNeg
#print axioms Peanlib.CloudGroupPowerAdditiveDual.subNScalarNeg
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `sub_nsmul_neg | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @natCast_sub_natCast_zsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.castSubZScalar
#print axioms Peanlib.CloudGroupPowerAdditiveDual.castSubZScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `natCast_sub_natCast_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @natCast_sub_one_zsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.castSubOneZScalar
#print axioms Peanlib.CloudGroupPowerAdditiveDual.castSubOneZScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `natCast_sub_one_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @one_sub_natCast_zsmul
#check @Peanlib.CloudGroupPowerAdditiveDual.oneSubCastZScalar
#print axioms Peanlib.CloudGroupPowerAdditiveDual.oneSubCastZScalar
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `one_sub_natCast_zsmul | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zsmul_add_comm
#check @Peanlib.CloudGroupPowerAdditiveDual.zScalarAddComm
#print axioms Peanlib.CloudGroupPowerAdditiveDual.zScalarAddComm
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zsmul_add_comm | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zsmul_add
#check @Peanlib.CloudGroupPowerAdditiveDual.zScalarAdd
#print axioms Peanlib.CloudGroupPowerAdditiveDual.zScalarAdd
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zsmul_add | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @nsmul_sub
#check @Peanlib.CloudGroupPowerAdditiveDual.nScalarSub
#print axioms Peanlib.CloudGroupPowerAdditiveDual.nScalarSub
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `nsmul_sub | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zsmul_sub
#check @Peanlib.CloudGroupPowerAdditiveDual.zScalarSub
#print axioms Peanlib.CloudGroupPowerAdditiveDual.zScalarSub
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zsmul_sub | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
