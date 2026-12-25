import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem natAbs_even {n:Int} : Even n.natAbs↔Even n :=
  evenAbsCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natAbs_even
  let t ← getConstInfo ``Peanlib.IntParityPort.natAbs_even
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natAbs_even"
  let ax ← collectAxioms ``Peanlib.IntParityPort.natAbs_even
  unless ax.isEmpty do throwError "Axioms in Int.natAbs_even: {ax}"
  logInfo "exact zero-axiom: Int.natAbs_even"
