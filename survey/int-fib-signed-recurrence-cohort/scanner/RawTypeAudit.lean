import IntFibRecSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.fib_neg,`Int.fib_neg_natCast,`Int.fib_add_two,`Int.fib_eq_fib_add_two_sub_fib_add_one,`Int.fib_add_one,`Int.gcd_fib,`Int.fib_dvd] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
