import IntPrimeSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  for name in [`Int.Prime.dvd_mul,`Int.Prime.dvd_mul',`Int.Prime.dvd_pow,`Int.Prime.dvd_pow',`prime_two_or_dvd_of_dvd_two_mul_pow_self_two,`Int.isCoprime_iff_nat_coprime,`Int.prime_iff_natAbs_prime,`Int.exists_prime_and_dvd,`Int.gcd_ne_one_iff_gcd_mul_right_ne_one,`Int.isCoprime_two_left,`Int.isCoprime_two_right] do
    let c ← getConstInfo name
    let mut ax : Array Name := #[]
    for d in c.type.getUsedConstants do
      for a in ← collectAxioms d do
        unless ax.contains a do ax := ax.push a
    logInfo m!"RAW_TYPE {name}: {ax}"
