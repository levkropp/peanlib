import IntScalarSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.IntScalarPort
open Peanlib.IntScalar
theorem pow_right_injective {a:Int} (h:1<a.natAbs) : Function.Injective (fun n:Nat=>Int.pow a n) :=
  powInjectiveCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative h
end Peanlib.IntScalarPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.pow_right_injective
  let t ← getConstInfo ``Peanlib.IntScalarPort.pow_right_injective
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.pow_right_injective"
  let ax ← collectAxioms ``Peanlib.IntScalarPort.pow_right_injective
  unless ax.isEmpty do throwError "Axioms in Int.pow_right_injective: {ax}"
  logInfo "exact zero-axiom: Int.pow_right_injective"
