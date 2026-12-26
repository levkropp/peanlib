import PellSecondSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Pell.xy_succ_succ,`Pell.xn_succ_succ,`Pell.yn_succ_succ,`Pell.xz_succ_succ,`Pell.yz_succ_succ,`Pell.pellZd_succ_succ] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
