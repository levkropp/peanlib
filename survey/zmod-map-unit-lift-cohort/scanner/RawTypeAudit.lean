import ZModMapSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`ZMod.castHom_surjective,`ZMod.unitsMap_val,`ZMod.isUnit_cast_of_dvd,`ZMod.unitsMap_surjective,`ZMod.eq_unit_mul_divisor] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
#check @ZMod.castHom_surjective
#check @ZMod.unitsMap_val
#check @ZMod.isUnit_cast_of_dvd
#check @ZMod.unitsMap_surjective
#check @ZMod.eq_unit_mul_divisor
