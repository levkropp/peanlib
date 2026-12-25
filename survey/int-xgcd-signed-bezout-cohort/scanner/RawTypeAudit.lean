import IntXgcdSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Nat.xgcdAux_fst,`Int.gcd_eq_gcd_ab,`Int.gcd_greatest,`Int.gcd_dvd_iff,`Int.exists_gcd_one,`Int.exists_gcd_one',`Int.ne_zero_of_gcd,`Int.gcd_least_linear] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
