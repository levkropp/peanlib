import PythagoreanPrimitiveSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`PythagoreanTriple.isPrimitiveClassified_of_coprime_of_odd_of_pos,`PythagoreanTriple.isPrimitiveClassified_of_coprime_of_pos,`PythagoreanTriple.isPrimitiveClassified_of_coprime,`PythagoreanTriple.classified,`PythagoreanTriple.coprime_classification'] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
