import IntNormalizeSupport
import IntNormalizeReplay_gcd_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem coe_gcd (i j:Int) : Int.ofNat (Int.gcd i j)=gcdN i j :=
  gcdCastCF IntNormalizeReplay_gcd_total.exportedNegative i j
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.coe_gcd
  let t ← getConstInfo ``Peanlib.IntNormalizePort.coe_gcd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.coe_gcd"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.coe_gcd
  unless ax.isEmpty do throwError "Axioms in Int.coe_gcd: {ax}"
  logInfo "exact zero-axiom: Int.coe_gcd"
