import IntSqrtSupport
import IntSqrtReplay_sqrt_total
import Lean.Util.CollectAxioms
namespace Peanlib.IntSqrtPort
open Peanlib.IntSqrt Peanlib.ENatPowCompare
theorem sqrt_nonneg (n:Int) : 0≤iRoot n :=
  iRootNonnegCF IntSqrtReplay_sqrt_total.exportedNegative n
end Peanlib.IntSqrtPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.sqrt_nonneg
  let t ← getConstInfo ``Peanlib.IntSqrtPort.sqrt_nonneg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.sqrt_nonneg"
  let ax ← collectAxioms ``Peanlib.IntSqrtPort.sqrt_nonneg
  unless ax.isEmpty do throwError "Axioms in Int.sqrt_nonneg: {ax}"
  logInfo "exact zero-axiom: Int.sqrt_nonneg"
