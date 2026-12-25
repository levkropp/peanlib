import IntNormalizeSupport
import IntNormalizeReplay_lcm_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem coe_lcm (i j:Int) : Int.ofNat (Int.lcm i j)=lcmN i j :=
  lcmCastCF IntNormalizeReplay_lcm_total.exportedNegative i j
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.coe_lcm
  let t ← getConstInfo ``Peanlib.IntNormalizePort.coe_lcm
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.coe_lcm"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.coe_lcm
  unless ax.isEmpty do throwError "Axioms in Int.coe_lcm: {ax}"
  logInfo "exact zero-axiom: Int.coe_lcm"
