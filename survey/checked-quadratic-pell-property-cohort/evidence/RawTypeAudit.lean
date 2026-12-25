import PellPropertySupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Pell.Solution₁.prop,`Pell.Solution₁.prop_x,`Pell.Solution₁.prop_y,`Pell.is_pell_solution_iff_mem_unitary] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
