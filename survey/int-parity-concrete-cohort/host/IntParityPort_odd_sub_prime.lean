import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem odd_sub_prime {m n:Int} : iOdd (m-n)↔(iOdd n↔Even m) :=
  oddSubRevCF Replay_parity_auto_b08834f2b77d044a.exportedNegative m n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.odd_sub'
  let t ← getConstInfo ``Peanlib.IntParityPort.odd_sub_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.odd_sub'"
  let ax ← collectAxioms ``Peanlib.IntParityPort.odd_sub_prime
  unless ax.isEmpty do throwError "Axioms in Int.odd_sub': {ax}"
  logInfo "exact zero-axiom: Int.odd_sub'"
