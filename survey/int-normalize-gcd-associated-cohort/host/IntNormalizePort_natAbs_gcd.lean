import IntNormalizeSupport
import IntNormalizeReplay_gcd_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem natAbs_gcd (i j:Int) : (gcdN i j).natAbs=Int.gcd i j :=
  gcdAbsCF IntNormalizeReplay_gcd_total.exportedNegative i j
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_gcd
  let t ← getConstInfo ``Peanlib.IntNormalizePort.natAbs_gcd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natAbs_gcd"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.natAbs_gcd
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_gcd: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_gcd"
