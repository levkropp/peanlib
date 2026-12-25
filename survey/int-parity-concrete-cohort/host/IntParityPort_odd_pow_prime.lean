import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem odd_pow_prime {m:Int} {n:Nat} (h:n≠0) : iOdd (Int.pow m n)↔iOdd m :=
  oddPowNonzeroCF Replay_parity_auto_b08834f2b77d044a.exportedNegative Replay_divext_auto_8023228f2c6e6f69.exportedNegative m h
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.odd_pow'
  let t ← getConstInfo ``Peanlib.IntParityPort.odd_pow_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.odd_pow'"
  let ax ← collectAxioms ``Peanlib.IntParityPort.odd_pow_prime
  unless ax.isEmpty do throwError "Axioms in Int.odd_pow': {ax}"
  logInfo "exact zero-axiom: Int.odd_pow'"
