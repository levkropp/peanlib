import ZModUnitSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let name := `ZMod.prime_ne_zero
  let c ← getConstInfo name
  let mut ax : Array Name := #[]
  for d in c.type.getUsedConstants do
    for a in ← collectAxioms d do
      unless ax.contains a do ax := ax.push a
  logInfo m!"RAW_TYPE {name}: {ax}"
