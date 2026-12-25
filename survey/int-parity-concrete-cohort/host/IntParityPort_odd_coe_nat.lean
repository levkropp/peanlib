import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem odd_coe_nat (n:Nat) : iOdd (Int.ofNat n)↔nOdd n :=
  oddCastCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.odd_coe_nat
  let t ← getConstInfo ``Peanlib.IntParityPort.odd_coe_nat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.odd_coe_nat"
  let ax ← collectAxioms ``Peanlib.IntParityPort.odd_coe_nat
  unless ax.isEmpty do throwError "Axioms in Int.odd_coe_nat: {ax}"
  logInfo "exact zero-axiom: Int.odd_coe_nat"
