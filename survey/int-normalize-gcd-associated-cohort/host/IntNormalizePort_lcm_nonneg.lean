import IntNormalizeSupport
import IntNormalizeReplay_lcm_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem lcm_nonneg (i j:Int) : 0≤lcmN i j :=
  lcmNonnegCF IntNormalizeReplay_lcm_total.exportedNegative i j
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.lcm_nonneg
  let t ← getConstInfo ``Peanlib.IntNormalizePort.lcm_nonneg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.lcm_nonneg"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.lcm_nonneg
  unless ax.isEmpty do throwError "Axioms in Int.lcm_nonneg: {ax}"
  logInfo "exact zero-axiom: Int.lcm_nonneg"
