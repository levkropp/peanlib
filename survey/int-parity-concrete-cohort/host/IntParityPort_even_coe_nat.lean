import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem even_coe_nat (n:Nat) : Even (Int.ofNat n)↔Even n :=
  evenCastCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.even_coe_nat
  let t ← getConstInfo ``Peanlib.IntParityPort.even_coe_nat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.even_coe_nat"
  let ax ← collectAxioms ``Peanlib.IntParityPort.even_coe_nat
  unless ax.isEmpty do throwError "Axioms in Int.even_coe_nat: {ax}"
  logInfo "exact zero-axiom: Int.even_coe_nat"
