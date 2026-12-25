import IntSqrtSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.sqrt_eq,`Int.exists_mul_self,`Int.sqrt_nonneg,`Int.sqrt_natCast,`Int.sqrt_ofNat,`Int.abs_le_sqrt,`Int.abs_le_sqrt_iff_sq_le] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
