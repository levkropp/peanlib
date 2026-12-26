import BinaryGcdSizeSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`PosNum.size_to_nat,`PosNum.size_eq_natSize,`PosNum.natSize_to_nat,`Num.size_to_nat,`Num.size_eq_natSize,`Num.natSize_to_nat,`PosNum.natSize_pos,`Num.gcd_to_nat_aux,`Num.gcd_to_nat,`ZNum.gcd_to_nat,`PosNum.to_nat_eq_succ_pred,`PosNum.to_int_eq_succ_pred,`ZNum.abs_to_nat,`ZNum.to_int_inj,`ZNum.div_to_int,`ZNum.mod_to_int,`ZNum.div_zero] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
