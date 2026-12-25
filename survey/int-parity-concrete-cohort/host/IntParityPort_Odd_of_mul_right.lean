import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem Odd_of_mul_right {m n:Int} (h:iOdd (m*n)) : iOdd n :=
  ((oddMulCF Replay_parity_auto_b08834f2b77d044a.exportedNegative m n).mp h).2
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.Odd.of_mul_right
  let t ← getConstInfo ``Peanlib.IntParityPort.Odd_of_mul_right
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.Odd.of_mul_right"
  let ax ← collectAxioms ``Peanlib.IntParityPort.Odd_of_mul_right
  unless ax.isEmpty do throwError "Axioms in Int.Odd.of_mul_right: {ax}"
  logInfo "exact zero-axiom: Int.Odd.of_mul_right"
