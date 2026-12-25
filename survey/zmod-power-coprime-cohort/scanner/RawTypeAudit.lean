import ZModPowerCoprimeSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`ZMod.eq_zero_iff_gcd_ne_one,`ZMod.ne_zero_of_gcd_eq_one,`ZMod.eq_zero_of_gcd_ne_one,`ZMod.val_pow,`ZMod.val_pow_le,`ZMod.natCast_pow_eq_zero_of_le] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
