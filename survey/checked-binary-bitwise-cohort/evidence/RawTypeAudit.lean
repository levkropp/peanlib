import BinaryBitwiseSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`PosNum.shiftl_succ_eq_bit0_shiftl,`Num.castNum_shiftLeft,`Num.castNum_shiftRight,`Num.castNum_testBit,`Num.castNum_or,`Num.castNum_and,`Num.castNum_ldiff,`Num.castNum_xor] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
