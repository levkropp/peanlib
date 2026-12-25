import SqLeSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Zsqrtd.sqLe_of_le,`Zsqrtd.sqLe_add_mixed,`Zsqrtd.sqLe_add,`Zsqrtd.sqLe_smul,`Zsqrtd.sqLe_cancel] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
