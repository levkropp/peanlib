import IntPrimeSupport
import ZModXgcdReplay_458331cfd9516096
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntPrimePort
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntParity Peanlib.IntFib Peanlib.Compare
theorem Prime_dvd_mul_prime {m n:Int} {p:Nat} (hp:znatPrime p) (h:Int.ofNat p∣m*n) : Int.ofNat p∣m∨Int.ofNat p∣n :=
  primeDvdMulSignedCastCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative hp h
end Peanlib.IntPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.Prime.dvd_mul'
  let t ← getConstInfo ``Peanlib.IntPrimePort.Prime_dvd_mul_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.Prime.dvd_mul'"
  let ax ← collectAxioms ``Peanlib.IntPrimePort.Prime_dvd_mul_prime
  unless ax.isEmpty do throwError "Axioms in Int.Prime.dvd_mul': {ax}"
  logInfo "exact zero-axiom: Int.Prime.dvd_mul'"
