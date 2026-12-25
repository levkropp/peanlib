import IntInitPrimeSupport
import Mathlib.Data.Int.DivMod
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.not_prime_of_int_mul,`Int.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul,`Int.Prime.dvd_natAbs_of_coe_dvd_sq,`Int.natCast_div,`Int.natCast_mod,`Int.natMod_lt,`Int.fdiv_fdiv_eq_fdiv_mul,`Int.mul_ediv_le_mul_ediv_assoc,`Int.exists_lt_and_lt_iff_not_dvd] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
