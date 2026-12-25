import IntModEqCompletionSupport
import ModeqReplay_cf5130c66e05c95b
import Lean.Util.CollectAxioms
namespace Peanlib.IntModEqCompletionPort
open Peanlib.IntModEqCompletion
theorem ModEq_pow {n a b:Int} (m:Nat) (h:Int.ModEq n a b) : Int.ModEq n (Int.pow a m) (Int.pow b m) :=
  modPowCF Replay_modeq_auto_cf5130c66e05c95b.exportedNegative Replay_divext_auto_8023228f2c6e6f69.exportedNegative m h
end Peanlib.IntModEqCompletionPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.pow
  let t ← getConstInfo ``Peanlib.IntModEqCompletionPort.ModEq_pow
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ModEq.pow"
  let ax ← collectAxioms ``Peanlib.IntModEqCompletionPort.ModEq_pow
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.pow: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.pow"
