import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem ne_of_odd_add {m n:Int} (h:iOdd (m+n)) : m≠n :=
  oddAddNeCF Replay_parity_auto_b08834f2b77d044a.exportedNegative h
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ne_of_odd_add
  let t ← getConstInfo ``Peanlib.IntParityPort.ne_of_odd_add
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ne_of_odd_add"
  let ax ← collectAxioms ``Peanlib.IntParityPort.ne_of_odd_add
  unless ax.isEmpty do throwError "Axioms in Int.ne_of_odd_add: {ax}"
  logInfo "exact zero-axiom: Int.ne_of_odd_add"
