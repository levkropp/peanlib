import PellSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Pell.Solution₁.x_one,`Pell.Solution₁.y_one,`Pell.Solution₁.x_mul,`Pell.Solution₁.y_mul,`Pell.Solution₁.x_inv,`Pell.Solution₁.y_inv,`Pell.Solution₁.x_neg,`Pell.Solution₁.y_neg,`Pell.Solution₁.x_mk,`Pell.Solution₁.y_mk,`Pell.Solution₁.coe_mk] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
