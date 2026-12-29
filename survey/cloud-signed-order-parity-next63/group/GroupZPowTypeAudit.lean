import GroupZPowPort
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @zpow_right_strictMono
#check @Peanlib.CloudOrderedZPow.expStrict
#print axioms Peanlib.CloudOrderedZPow.expStrict
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_right_strictMono | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_right_strictAnti
#check @Peanlib.CloudOrderedZPow.expAnti
#print axioms Peanlib.CloudOrderedZPow.expAnti
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_right_strictAnti | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_right_inj
#check @Peanlib.CloudOrderedZPow.expEqIff
#print axioms Peanlib.CloudOrderedZPow.expEqIff
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_right_inj | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_right_mono
#check @Peanlib.CloudOrderedZPow.expMono
#print axioms Peanlib.CloudOrderedZPow.expMono
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_right_mono | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_le_zpow_right
#check @Peanlib.CloudOrderedZPow.expLE
#print axioms Peanlib.CloudOrderedZPow.expLE
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_le_zpow_right | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_lt_zpow_right
#check @Peanlib.CloudOrderedZPow.expLT
#print axioms Peanlib.CloudOrderedZPow.expLT
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_lt_zpow_right | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_le_zpow_iff_right
#check @Peanlib.CloudOrderedZPow.expLeIff
#print axioms Peanlib.CloudOrderedZPow.expLeIff
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_le_zpow_iff_right | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_lt_zpow_iff_right
#check @Peanlib.CloudOrderedZPow.expLtIff
#print axioms Peanlib.CloudOrderedZPow.expLtIff
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_lt_zpow_iff_right | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_left_strictMono
#check @Peanlib.CloudOrderedZPow.baseStrict
#print axioms Peanlib.CloudOrderedZPow.baseStrict
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_left_strictMono | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_left_mono
#check @Peanlib.CloudOrderedZPow.baseMono
#print axioms Peanlib.CloudOrderedZPow.baseMono
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_left_mono | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_le_zpow_left
#check @Peanlib.CloudOrderedZPow.baseLE
#print axioms Peanlib.CloudOrderedZPow.baseLE
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_le_zpow_left | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_lt_zpow_left
#check @Peanlib.CloudOrderedZPow.baseLT
#print axioms Peanlib.CloudOrderedZPow.baseLT
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_lt_zpow_left | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_le_zpow_iff_left
#check @Peanlib.CloudOrderedZPow.baseLeIff
#print axioms Peanlib.CloudOrderedZPow.baseLeIff
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_le_zpow_iff_left | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @zpow_lt_zpow_iff_left
#check @Peanlib.CloudOrderedZPow.baseLtIff
#print axioms Peanlib.CloudOrderedZPow.baseLtIff
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `zpow_lt_zpow_iff_left | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
