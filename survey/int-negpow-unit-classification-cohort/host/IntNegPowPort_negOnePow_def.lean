import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem negOnePow_def (n:Int) : negPow n=uZPow uNegOne n :=
  negPowDefCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.negOnePow_def
  let t ← getConstInfo ``Peanlib.IntNegPowPort.negOnePow_def
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.negOnePow_def"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.negOnePow_def
  unless ax.isEmpty do throwError "Axioms in Int.negOnePow_def: {ax}"
  logInfo "exact zero-axiom: Int.negOnePow_def"
