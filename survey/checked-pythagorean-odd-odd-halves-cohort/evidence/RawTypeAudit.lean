import PythagoreanOddHalfSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [(Name.str (Name.num `_private.Mathlib.NumberTheory.PythagoreanTriples 0) "coprime_sq_sub_sq_sum_of_odd_odd")] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
