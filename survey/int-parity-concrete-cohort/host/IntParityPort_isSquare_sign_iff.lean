import IntParitySupport
import IntSqrtReplay_nat_sqrt_eq
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem isSquare_sign_iff {z:Int} : iSquare z.sign↔0≤z :=
  iSquareSignCF IntSqrtReplay_nat_sqrt_eq.exportedNegative z
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isSquare_sign_iff
  let t ← getConstInfo ``Peanlib.IntParityPort.isSquare_sign_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isSquare_sign_iff"
  let ax ← collectAxioms ``Peanlib.IntParityPort.isSquare_sign_iff
  unless ax.isEmpty do throwError "Axioms in Int.isSquare_sign_iff: {ax}"
  logInfo "exact zero-axiom: Int.isSquare_sign_iff"
