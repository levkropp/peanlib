import BinaryCompareSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`PosNum.cmp_to_nat,`PosNum.lt_to_nat,`PosNum.le_to_nat,`PosNum.cmp_swap,`PosNum.cmp_eq,`PosNum.le_iff_cmp,`Num.cmp_to_nat,`Num.lt_to_nat,`Num.le_to_nat,`Num.cmp_swap,`Num.cmp_eq,`Num.le_iff_cmp,`ZNum.cmp_to_int,`ZNum.lt_to_int,`ZNum.le_to_int] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
