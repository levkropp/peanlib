import PellPeriodSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Pell.xn_modEq_x2n_add_lem,`Pell.xn_modEq_x2n_add,`Pell.xn_modEq_x2n_sub_lem,`Pell.xn_modEq_x2n_sub,`Pell.xn_modEq_x4n_add,`Pell.xn_modEq_x4n_sub] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
