import IntNormalizeSupport
import IntNormalizeReplay_gcd_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem gcd_eq_natAbs {a b:Int} : Int.gcd a b=Nat.gcd a.natAbs b.natAbs :=
  gcdNativeCF IntNormalizeReplay_gcd_total.exportedNegative a b
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_eq_natAbs
  let t ← getConstInfo ``Peanlib.IntNormalizePort.gcd_eq_natAbs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.gcd_eq_natAbs"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.gcd_eq_natAbs
  unless ax.isEmpty do throwError "Axioms in Int.gcd_eq_natAbs: {ax}"
  logInfo "exact zero-axiom: Int.gcd_eq_natAbs"
