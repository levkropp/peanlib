import BinaryCastArithmeticSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`PosNum.succ_to_nat,`PosNum.add_to_nat,`PosNum.mul_to_nat,`PosNum.to_nat_pos,`PosNum.bit_to_nat,`Num.bit_to_nat,`Num.succ'_to_nat,`Num.succ_to_nat,`Num.add_to_nat,`Num.mul_to_nat,`PosNum.to_nat_inj,`Num.to_nat_inj,`Num.toNat_injective,`PosNum.lt_iff_cmp,`Num.lt_iff_cmp,`PosNum.pred_to_nat,`Num.ofNat'_bit,`Num.ofNat'_succ,`Num.add_ofNat',`Num.add_of_nat,`PosNum.of_to_nat',`PosNum.of_to_nat,`Num.of_to_nat',`Num.of_to_nat,`Num.to_of_nat,`Num.of_nat_inj,`Num.dvd_to_nat,`PosNum.dvd_to_nat,`ZNum.dvd_to_int,`ZNum.mul_to_int,`Num.add_toZNum,`Num.succ_ofInt',`ZNum.ofInt'_neg,`ZNum.neg_of_int,`ZNum.of_to_int',`ZNum.of_to_int,`ZNum.to_of_int,`ZNum.abs_toZNum,`Num.ofZNum_toNat,`Num.ofZNum'_toNat] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
