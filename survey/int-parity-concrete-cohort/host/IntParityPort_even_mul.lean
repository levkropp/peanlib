import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem even_mul {m n:Int} : Even (m*n)↔Even m∨Even n :=
  evenMulCF Replay_parity_auto_b08834f2b77d044a.exportedNegative m n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.even_mul
  let t ← getConstInfo ``Peanlib.IntParityPort.even_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.even_mul"
  let ax ← collectAxioms ``Peanlib.IntParityPort.even_mul
  unless ax.isEmpty do throwError "Axioms in Int.even_mul: {ax}"
  logInfo "exact zero-axiom: Int.even_mul"
