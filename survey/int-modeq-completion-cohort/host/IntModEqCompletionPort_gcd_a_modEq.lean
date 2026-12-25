import IntModEqCompletionSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntModEqCompletionPort
open Peanlib.IntModEqCompletion
theorem gcd_a_modEq (a b:Nat) : Int.ModEq (Int.ofNat b) (Int.ofNat a*Nat.gcdA a b) (Int.ofNat (Nat.gcd a b)) :=
  gcdModCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative Replay_modeq_auto_0c884883ada34103.exportedNegative a b
end Peanlib.IntModEqCompletionPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.gcd_a_modEq
  let t ← getConstInfo ``Peanlib.IntModEqCompletionPort.gcd_a_modEq
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.gcd_a_modEq"
  let ax ← collectAxioms ``Peanlib.IntModEqCompletionPort.gcd_a_modEq
  unless ax.isEmpty do throwError "Axioms in Int.gcd_a_modEq: {ax}"
  logInfo "exact zero-axiom: Int.gcd_a_modEq"
