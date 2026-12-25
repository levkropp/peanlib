import IntFibSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.fib_natCast,`Int.fib_zero,`Int.fib_one,`Int.fib_two,`Int.fib_neg_one,`Int.fib_neg_two,`Int.fib_of_nonneg,`Int.fib_of_odd,`Int.fib_two_mul_add_one_eq_natFib_natAbs,`Int.fib_two_mul_add_one_pos,`Int.fib_eq_zero] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
