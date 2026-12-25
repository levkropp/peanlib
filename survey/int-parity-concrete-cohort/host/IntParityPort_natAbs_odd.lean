import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem natAbs_odd {n:Int} : nOdd n.natAbs↔iOdd n :=
  oddAbsCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_odd
  let t ← getConstInfo ``Peanlib.IntParityPort.natAbs_odd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natAbs_odd"
  let ax ← collectAxioms ``Peanlib.IntParityPort.natAbs_odd
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_odd: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_odd"
