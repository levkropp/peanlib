import IntRangeSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.mem_range_iff,`Int.natCast_covBy,`Int.strictMonoOn_natAbs,`Int.strictAntiOn_natAbs,`Int.injOn_natAbs_Ici,`Int.injOn_natAbs_Iic] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
