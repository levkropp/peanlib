import IntParitySupport
import IntSqrtReplay_nat_sqrt_eq
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem isSquare_ofNat_iff {n:Nat} : iSquare (Int.ofNat n)↔nSquare n :=
  iSquareCastCF IntSqrtReplay_nat_sqrt_eq.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isSquare_ofNat_iff
  let t ← getConstInfo ``Peanlib.IntParityPort.isSquare_ofNat_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isSquare_ofNat_iff"
  let ax ← collectAxioms ``Peanlib.IntParityPort.isSquare_ofNat_iff
  unless ax.isEmpty do throwError "Axioms in Int.isSquare_ofNat_iff: {ax}"
  logInfo "exact zero-axiom: Int.isSquare_ofNat_iff"
