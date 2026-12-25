import PellRecurrenceSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Pell.xn_zero,`Pell.yn_zero,`Pell.xn_one,`Pell.yn_one,`Pell.xn_succ,`Pell.yn_succ,`Pell.xz_succ,`Pell.yz_succ,`Pell.pell_val,`Pell.re_pellZd,`Pell.im_pellZd,`Pell.pellZd_succ] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
