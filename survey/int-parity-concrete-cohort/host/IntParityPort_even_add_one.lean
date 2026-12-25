import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem even_add_one {n:Int} : Even (n+1)↔¬Even n :=
  Peanlib.IntParity.evenNextCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.even_add_one
  let t ← getConstInfo ``Peanlib.IntParityPort.even_add_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.even_add_one"
  let ax ← collectAxioms ``Peanlib.IntParityPort.even_add_one
  unless ax.isEmpty do throwError "Axioms in Int.even_add_one: {ax}"
  logInfo "exact zero-axiom: Int.even_add_one"
