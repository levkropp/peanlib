import IntModEqCompletionSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntModEqCompletionPort
open Peanlib.IntModEqCompletion
theorem mod_coprime {a b:Nat} (hab:Nat.gcd a b=1) : ∃ y:Int,Int.ModEq (Int.ofNat b) (Int.ofNat a*y) 1 :=
  coprimeModCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative Replay_modeq_auto_0c884883ada34103.exportedNegative hab
end Peanlib.IntModEqCompletionPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mod_coprime
  let t ← getConstInfo ``Peanlib.IntModEqCompletionPort.mod_coprime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.mod_coprime"
  let ax ← collectAxioms ``Peanlib.IntModEqCompletionPort.mod_coprime
  unless ax.isEmpty do throwError "Axioms in Int.mod_coprime: {ax}"
  logInfo "exact zero-axiom: Int.mod_coprime"
