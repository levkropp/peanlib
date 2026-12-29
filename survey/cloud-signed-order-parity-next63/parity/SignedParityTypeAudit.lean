import SignedParityPort
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Even.neg_zpow
#check @Peanlib.CloudSignedParity.evenZPower
#print axioms Peanlib.CloudSignedParity.evenZPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `Even.neg_zpow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @Even.neg_one_zpow
#check @Peanlib.CloudSignedParity.evenZOne
#print axioms Peanlib.CloudSignedParity.evenZOne
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `Even.neg_one_zpow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @Odd.neg_zpow
#check @Peanlib.CloudSignedParity.oddZPower
#print axioms Peanlib.CloudSignedParity.oddZPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `Odd.neg_zpow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @Odd.neg_one_zpow
#check @Peanlib.CloudSignedParity.oddZOne
#print axioms Peanlib.CloudSignedParity.oddZOne
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `Odd.neg_one_zpow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
