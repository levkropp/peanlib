import IntGcdSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.ModEq.instRefl,`Int.ModEq.instIsTrans,`Int.natCast_modEq_iff,`Int.modEq_and_modEq_iff_modEq_mul] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
