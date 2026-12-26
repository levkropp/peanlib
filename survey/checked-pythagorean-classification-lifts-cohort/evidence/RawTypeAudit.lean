import PythagoreanClassSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`PythagoreanTriple.gcd_dvd,`PythagoreanTriple.normalize,`PythagoreanTriple.coprime_of_coprime,`PythagoreanTriple.mul_isClassified,`PythagoreanTriple.isClassified_of_isPrimitiveClassified,`PythagoreanTriple.isClassified_of_normalize_isPrimitiveClassified,`PythagoreanTriple.isPrimitiveClassified_of_coprime_of_zero_left] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
