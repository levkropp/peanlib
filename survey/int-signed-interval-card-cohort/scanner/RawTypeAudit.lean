import IntIntervalSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.card_Icc,`Int.card_Ico,`Int.card_Ioc,`Int.card_Ioo,`Int.card_uIcc,`Int.card_Icc_of_le,`Int.card_Ico_of_le,`Int.card_Ioc_of_le,`Int.card_Ioo_of_lt,`Int.card_fintype_Icc_of_le,`Int.card_fintype_Ico_of_le,`Int.card_fintype_Ioc_of_le,`Int.card_fintype_Ioo_of_lt] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
