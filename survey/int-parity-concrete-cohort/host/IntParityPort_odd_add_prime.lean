import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem odd_add_prime {m n:Int} : iOdd (m+n)↔(iOdd n↔Even m) :=
  oddAddRevCF Replay_parity_auto_b08834f2b77d044a.exportedNegative m n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.odd_add'
  let t ← getConstInfo ``Peanlib.IntParityPort.odd_add_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.odd_add'"
  let ax ← collectAxioms ``Peanlib.IntParityPort.odd_add_prime
  unless ax.isEmpty do throwError "Axioms in Int.odd_add': {ax}"
  logInfo "exact zero-axiom: Int.odd_add'"
