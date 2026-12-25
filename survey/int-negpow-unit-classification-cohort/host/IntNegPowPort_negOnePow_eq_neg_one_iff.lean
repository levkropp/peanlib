import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem negOnePow_eq_neg_one_iff (n:Int) : negPow n=uNegOne↔iOdd n :=
  negPowEqNegOneCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.negOnePow_eq_neg_one_iff
  let t ← getConstInfo ``Peanlib.IntNegPowPort.negOnePow_eq_neg_one_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.negOnePow_eq_neg_one_iff"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.negOnePow_eq_neg_one_iff
  unless ax.isEmpty do throwError "Axioms in Int.negOnePow_eq_neg_one_iff: {ax}"
  logInfo "exact zero-axiom: Int.negOnePow_eq_neg_one_iff"
