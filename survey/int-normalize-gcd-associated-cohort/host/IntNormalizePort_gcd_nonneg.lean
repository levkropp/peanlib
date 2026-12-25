import IntNormalizeSupport
import IntNormalizeReplay_gcd_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem gcd_nonneg (i j:Int) : 0≤gcdN i j :=
  gcdNonnegCF IntNormalizeReplay_gcd_total.exportedNegative i j
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_nonneg
  let t ← getConstInfo ``Peanlib.IntNormalizePort.gcd_nonneg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.gcd_nonneg"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.gcd_nonneg
  unless ax.isEmpty do throwError "Axioms in Int.gcd_nonneg: {ax}"
  logInfo "exact zero-axiom: Int.gcd_nonneg"
