import IntModEqCompletionSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.modEq_iff_add_fac,`Int.ModEq.pow,`Int.gcd_a_modEq,`Int.mod_coprime,`Int.existsUnique_equiv,`Int.existsUnique_equiv_nat] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
