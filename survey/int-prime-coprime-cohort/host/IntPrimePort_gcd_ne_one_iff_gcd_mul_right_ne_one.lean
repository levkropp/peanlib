import IntPrimeSupport
import ZModXgcdReplay_458331cfd9516096
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntPrimePort
open Peanlib.IntPrime Peanlib.ZModInt Peanlib.IntParity Peanlib.IntFib Peanlib.Compare
theorem gcd_ne_one_iff_gcd_mul_right_ne_one {a:Int} {m n:Nat} : Int.gcd a (Int.ofNat m*Int.ofNat n)≠1↔Int.gcd a (Int.ofNat m)≠1∨Int.gcd a (Int.ofNat n)≠1 :=
  gcdNeOneMulCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative
end Peanlib.IntPrimePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_ne_one_iff_gcd_mul_right_ne_one
  let t ← getConstInfo ``Peanlib.IntPrimePort.gcd_ne_one_iff_gcd_mul_right_ne_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.gcd_ne_one_iff_gcd_mul_right_ne_one"
  let ax ← collectAxioms ``Peanlib.IntPrimePort.gcd_ne_one_iff_gcd_mul_right_ne_one
  unless ax.isEmpty do throwError "Axioms in Int.gcd_ne_one_iff_gcd_mul_right_ne_one: {ax}"
  logInfo "exact zero-axiom: Int.gcd_ne_one_iff_gcd_mul_right_ne_one"
