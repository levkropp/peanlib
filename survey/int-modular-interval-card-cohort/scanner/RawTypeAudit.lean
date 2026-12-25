import IntIntervalCountRatSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.Ioc_filter_modEq_card,`Int.Ioc_filter_dvd_card,`Int.Ico_filter_modEq_card,`Int.Ico_filter_dvd_card] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
