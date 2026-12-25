import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem even_pow_prime {m:Int} {n:Nat} (h:n≠0) : Even (Int.pow m n)↔Even m :=
  evenPowNonzeroCF Replay_parity_auto_b08834f2b77d044a.exportedNegative Replay_divext_auto_8023228f2c6e6f69.exportedNegative m h
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.even_pow'
  let t ← getConstInfo ``Peanlib.IntParityPort.even_pow_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.even_pow'"
  let ax ← collectAxioms ``Peanlib.IntParityPort.even_pow_prime
  unless ax.isEmpty do throwError "Axioms in Int.even_pow': {ax}"
  logInfo "exact zero-axiom: Int.even_pow'"
