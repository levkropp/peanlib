import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem even_mul_pred_self (n:Int) : Even (n*(n-1)) :=
  evenMulPrevCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.even_mul_pred_self
  let t ← getConstInfo ``Peanlib.IntParityPort.even_mul_pred_self
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.even_mul_pred_self"
  let ax ← collectAxioms ``Peanlib.IntParityPort.even_mul_pred_self
  unless ax.isEmpty do throwError "Axioms in Int.even_mul_pred_self: {ax}"
  logInfo "exact zero-axiom: Int.even_mul_pred_self"
