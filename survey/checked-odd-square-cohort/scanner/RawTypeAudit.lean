import OddSquareSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.sq_mod_four_eq_one_of_odd,`Int.eight_dvd_sq_sub_one_of_odd,`Nat.eight_dvd_sq_sub_one_of_odd] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
