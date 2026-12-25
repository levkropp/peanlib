import IntNormalizeSupport
import IntNormalizeReplay_lcm_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem natAbs_lcm (i j:Int) : (lcmN i j).natAbs=Int.lcm i j :=
  lcmAbsCF IntNormalizeReplay_lcm_total.exportedNegative i j
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_lcm
  let t ← getConstInfo ``Peanlib.IntNormalizePort.natAbs_lcm
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natAbs_lcm"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.natAbs_lcm
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_lcm: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_lcm"
