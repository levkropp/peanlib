import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem odd_sign_iff {z:Int} : iOdd z.sign↔z≠0 :=
  oddSignCF Replay_parity_auto_b08834f2b77d044a.exportedNegative z
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.odd_sign_iff
  let t ← getConstInfo ``Peanlib.IntParityPort.odd_sign_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.odd_sign_iff"
  let ax ← collectAxioms ``Peanlib.IntParityPort.odd_sign_iff
  unless ax.isEmpty do throwError "Axioms in Int.odd_sign_iff: {ax}"
  logInfo "exact zero-axiom: Int.odd_sign_iff"
