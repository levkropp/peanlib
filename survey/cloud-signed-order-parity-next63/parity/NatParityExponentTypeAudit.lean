import NatParityExponentPort
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Even.pow_of_ne_zero
#check @Peanlib.CloudNatParityExponent.evenPower
#print axioms Peanlib.CloudNatParityExponent.evenPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `Even.pow_of_ne_zero | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @Odd.pow
#check @Peanlib.CloudNatParityExponent.oddPower
#print axioms Peanlib.CloudNatParityExponent.oddPower
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `Odd.pow | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @Odd.natCast
#check @Peanlib.CloudNatParityExponent.oddNatCast
#print axioms Peanlib.CloudNatParityExponent.oddNatCast
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `Odd.natCast | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @Odd.pow_add_pow_eq_zero
#check @Peanlib.CloudNatParityExponent.oddPowSumZero
#print axioms Peanlib.CloudNatParityExponent.oddPowSumZero
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `Odd.pow_add_pow_eq_zero | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
