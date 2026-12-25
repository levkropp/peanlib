import IntPrimeSupport
import ZModXgcdReplay_458331cfd9516096
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntPrimePort
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntParity Peanlib.IntFib Peanlib.Compare
theorem prime_two_or_dvd_of_dvd_two_mul_pow_self_two {m:Int} {p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣2*Int.pow m 2) : p=2∨p∣m.natAbs :=
  primeTwoOrCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative hp h
end Peanlib.IntPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``prime_two_or_dvd_of_dvd_two_mul_pow_self_two
  let t ← getConstInfo ``Peanlib.IntPrimePort.prime_two_or_dvd_of_dvd_two_mul_pow_self_two
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: prime_two_or_dvd_of_dvd_two_mul_pow_self_two"
  let ax ← collectAxioms ``Peanlib.IntPrimePort.prime_two_or_dvd_of_dvd_two_mul_pow_self_two
  unless ax.isEmpty do throwError "Axioms in prime_two_or_dvd_of_dvd_two_mul_pow_self_two: {ax}"
  logInfo "exact zero-axiom: prime_two_or_dvd_of_dvd_two_mul_pow_self_two"
