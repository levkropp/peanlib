import IntScalarSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.ofNat_dvd_natCast,`Int.natCast_dvd_ofNat,`Int.natCast_dvd,`Int.dvd_natCast,`Int.pow_right_injective,`Int.ModEq.listProd_one,`Int.ModEq.listSum_zero] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
