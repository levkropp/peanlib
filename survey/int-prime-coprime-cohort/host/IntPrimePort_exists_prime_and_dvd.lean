import IntPrimeSupport
import ZModXgcdReplay_458331cfd9516096
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntPrimePort
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntParity Peanlib.IntFib Peanlib.Compare
theorem exists_prime_and_dvd {n:Int} (hn:n.natAbs≠1) : ∃ p:Int,iPrime p∧p∣n :=
  existsPrimeSignedCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative hn
end Peanlib.IntPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.exists_prime_and_dvd
  let t ← getConstInfo ``Peanlib.IntPrimePort.exists_prime_and_dvd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.exists_prime_and_dvd"
  let ax ← collectAxioms ``Peanlib.IntPrimePort.exists_prime_and_dvd
  unless ax.isEmpty do throwError "Axioms in Int.exists_prime_and_dvd: {ax}"
  logInfo "exact zero-axiom: Int.exists_prime_and_dvd"
