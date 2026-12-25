import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem even_xor_odd_prime (n:Int) : ∃ k:Int,parityXor (n=2*k) (n=2*k+1) :=
  evenXorOddQuotCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.even_xor_odd'
  let t ← getConstInfo ``Peanlib.IntParityPort.even_xor_odd_prime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.even_xor_odd'"
  let ax ← collectAxioms ``Peanlib.IntParityPort.even_xor_odd_prime
  unless ax.isEmpty do throwError "Axioms in Int.even_xor_odd': {ax}"
  logInfo "exact zero-axiom: Int.even_xor_odd'"
