import IntModEqCompletionSupport
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.IntModEqCompletionPort
open Peanlib.IntModEqCompletion
theorem existsUnique_equiv_nat (a:Int) {b:Int} (hb:0<b) : ∃ z:Nat,Int.ofNat z<b ∧ Int.ModEq b (Int.ofNat z) a :=
  representativeCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative a hb
end Peanlib.IntModEqCompletionPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.existsUnique_equiv_nat
  let t ← getConstInfo ``Peanlib.IntModEqCompletionPort.existsUnique_equiv_nat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.existsUnique_equiv_nat"
  let ax ← collectAxioms ``Peanlib.IntModEqCompletionPort.existsUnique_equiv_nat
  unless ax.isEmpty do throwError "Axioms in Int.existsUnique_equiv_nat: {ax}"
  logInfo "exact zero-axiom: Int.existsUnique_equiv_nat"
