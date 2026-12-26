import PythagoreanBaseSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`sq_ne_two_fin_zmod_four,`Int.sq_ne_two_mod_four,`pythagoreanTriple_comm,`PythagoreanTriple.zero,`PythagoreanTriple.eq,`PythagoreanTriple.symm,`PythagoreanTriple.mul,`PythagoreanTriple.mul_iff,`PythagoreanTriple.even_odd_of_coprime,`PythagoreanTriple.ne_zero_of_coprime] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
