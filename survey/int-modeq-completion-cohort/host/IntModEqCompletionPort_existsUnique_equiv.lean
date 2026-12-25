import IntModEqCompletionSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.IntModEqCompletionPort
open Peanlib.IntModEqCompletion
theorem existsUnique_equiv (a:Int) {b:Int} (hb:0<b) : ∃ z:Int,0≤z ∧ z<b ∧ Int.ModEq b z a :=
  representativeIntCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative a hb
end Peanlib.IntModEqCompletionPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.existsUnique_equiv
  let t ← getConstInfo ``Peanlib.IntModEqCompletionPort.existsUnique_equiv
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.existsUnique_equiv"
  let ax ← collectAxioms ``Peanlib.IntModEqCompletionPort.existsUnique_equiv
  unless ax.isEmpty do throwError "Axioms in Int.existsUnique_equiv: {ax}"
  logInfo "exact zero-axiom: Int.existsUnique_equiv"
