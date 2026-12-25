import IntPrimeSupport
import ZModXgcdReplay_458331cfd9516096
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntPrimePort
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntParity Peanlib.IntFib Peanlib.Compare
theorem prime_iff_natAbs_prime {k:Int} : iPrime k↔znatPrime k.natAbs :=
  intPrimeIffCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative k
end Peanlib.IntPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.prime_iff_natAbs_prime
  let t ← getConstInfo ``Peanlib.IntPrimePort.prime_iff_natAbs_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.prime_iff_natAbs_prime"
  let ax ← collectAxioms ``Peanlib.IntPrimePort.prime_iff_natAbs_prime
  unless ax.isEmpty do throwError "Axioms in Int.prime_iff_natAbs_prime: {ax}"
  logInfo "exact zero-axiom: Int.prime_iff_natAbs_prime"
