import PellPowerSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let name := `Pell.xn_ge_a_pow
  let c ← getConstInfo name
  let mut ax : Array Name := #[]
  for d in c.type.getUsedConstants do
    for a in ← collectAxioms d do
      unless ax.contains a do ax := ax.push a
  logInfo m!"RAW_TYPE {name}: {ax}"
