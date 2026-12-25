import IntModEqCompletionSupport
import ModeqReplay_0c884883ada34103
import Lean.Util.CollectAxioms
namespace Peanlib.IntModEqCompletionPort
open Peanlib.IntModEqCompletion
theorem modEq_iff_add_fac {a b n:Int} : Int.ModEq n a b ↔ ∃ t:Int,b=a+n*t :=
  modEqAddCF Replay_modeq_auto_0c884883ada34103.exportedNegative
end Peanlib.IntModEqCompletionPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_iff_add_fac
  let t ← getConstInfo ``Peanlib.IntModEqCompletionPort.modEq_iff_add_fac
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.modEq_iff_add_fac"
  let ax ← collectAxioms ``Peanlib.IntModEqCompletionPort.modEq_iff_add_fac
  unless ax.isEmpty do throwError "Axioms in Int.modEq_iff_add_fac: {ax}"
  logInfo "exact zero-axiom: Int.modEq_iff_add_fac"
