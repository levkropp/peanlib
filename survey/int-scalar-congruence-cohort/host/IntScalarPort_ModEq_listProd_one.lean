import IntScalarSupport
import ModeqReplay_cf5130c66e05c95b
import Lean.Util.CollectAxioms
namespace Peanlib.IntScalarPort
open Peanlib.IntScalar
theorem ModEq_listProd_one {n:Int} {l:List Int} (h:∀ x∈l,Int.ModEq n x 1) : Int.ModEq n (intListProd l) 1 :=
  listProdOneCF Replay_modeq_auto_cf5130c66e05c95b.exportedNegative n l h
end Peanlib.IntScalarPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.listProd_one
  let t ← getConstInfo ``Peanlib.IntScalarPort.ModEq_listProd_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ModEq.listProd_one"
  let ax ← collectAxioms ``Peanlib.IntScalarPort.ModEq_listProd_one
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.listProd_one: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.listProd_one"
