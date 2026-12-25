import ZModPrimeSetSupport
import ZModMapHomExact
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`ZMod.not_isUnit_of_mem_primeFactors,`ZMod.unitsMap_def] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
#check @ZMod.unitsMap_def
