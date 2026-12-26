import BinaryDivSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Num.sub_to_nat,`PosNum.divMod_to_nat_aux,`PosNum.divMod_to_nat,`PosNum.div'_to_nat,`PosNum.mod'_to_nat,`Num.div_to_nat,`Num.mod_to_nat,`Num.div_zero,`Num.mod_zero,`PosNum.pred'_to_nat,`PosNum.pred'_succ',`PosNum.succ'_pred',`Num.pred_to_nat,`Num.ppred_to_nat,`Num.dvd_iff_mod_eq_zero] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
