import IntScalarSupport
import ModeqReplay_89db5769f79d04b3
import Lean.Util.CollectAxioms
namespace Peanlib.IntScalarPort
open Peanlib.IntScalar
theorem ModEq_listSum_zero {n:Int} {l:List Int} (h:∀ x∈l,Int.ModEq n x 0) : Int.ModEq n (intListSum l) 0 :=
  listSumZeroCF Replay_modeq_auto_89db5769f79d04b3.exportedNegative n l h
end Peanlib.IntScalarPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.listSum_zero
  let t ← getConstInfo ``Peanlib.IntScalarPort.ModEq_listSum_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ModEq.listSum_zero"
  let ax ← collectAxioms ``Peanlib.IntScalarPort.ModEq_listSum_zero
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.listSum_zero: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.listSum_zero"
