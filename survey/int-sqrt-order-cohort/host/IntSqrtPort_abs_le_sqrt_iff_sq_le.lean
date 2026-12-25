import IntSqrtSupport
import IntSqrtReplay_nat_le_sqrt
import Lean.Util.CollectAxioms
namespace Peanlib.IntSqrtPort
open Peanlib.IntSqrt Peanlib.ENatPowCompare
theorem abs_le_sqrt_iff_sq_le {a b:Int} (h:0≤b) : iAbs a≤iRoot b↔Int.pow a 2≤b :=
  iAbsRootPowCF IntSqrtReplay_nat_le_sqrt.exportedNegative h
end Peanlib.IntSqrtPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.abs_le_sqrt_iff_sq_le
  let t ← getConstInfo ``Peanlib.IntSqrtPort.abs_le_sqrt_iff_sq_le
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.abs_le_sqrt_iff_sq_le"
  let ax ← collectAxioms ``Peanlib.IntSqrtPort.abs_le_sqrt_iff_sq_le
  unless ax.isEmpty do throwError "Axioms in Int.abs_le_sqrt_iff_sq_le: {ax}"
  logInfo "exact zero-axiom: Int.abs_le_sqrt_iff_sq_le"
