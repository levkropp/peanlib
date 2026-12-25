import NatIntervalCountSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Nat.Ioc_filter_modEq_card,`Nat.Ico_filter_modEq_card,`Nat.count_modEq_card_eq_ceil,`Nat.count_modEq_card] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
