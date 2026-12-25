import MagnitudeSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`ZMod.val_one',`ZMod.val_neg',`ZMod.val_mul',`Int.natAbs_abs,`Int.natAbs_le_self_sq,`Int.le_self_sq] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
