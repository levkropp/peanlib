import IntSqrtSupport
import IntSqrtReplay_nat_le_sqrt
import Lean.Util.CollectAxioms
namespace Peanlib.IntSqrtPort
open Peanlib.IntSqrt Peanlib.ENatPowCompare
theorem abs_le_sqrt {a b:Int} (h:0≤b) : iAbs a≤iRoot b↔a*a≤b :=
  iAbsRootCF IntSqrtReplay_nat_le_sqrt.exportedNegative h
end Peanlib.IntSqrtPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.abs_le_sqrt
  let t ← getConstInfo ``Peanlib.IntSqrtPort.abs_le_sqrt
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.abs_le_sqrt"
  let ax ← collectAxioms ``Peanlib.IntSqrtPort.abs_le_sqrt
  unless ax.isEmpty do throwError "Axioms in Int.abs_le_sqrt: {ax}"
  logInfo "exact zero-axiom: Int.abs_le_sqrt"
