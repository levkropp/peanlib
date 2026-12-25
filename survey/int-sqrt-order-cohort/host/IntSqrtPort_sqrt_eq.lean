import IntSqrtSupport
import IntSqrtReplay_nat_sqrt_eq
import Lean.Util.CollectAxioms
namespace Peanlib.IntSqrtPort
open Peanlib.IntSqrt Peanlib.ENatPowCompare
theorem sqrt_eq (n:Int) : iRoot (n*n)=Int.ofNat n.natAbs :=
  iRootSquareCF IntSqrtReplay_nat_sqrt_eq.exportedNegative n
end Peanlib.IntSqrtPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.sqrt_eq
  let t ← getConstInfo ``Peanlib.IntSqrtPort.sqrt_eq
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.sqrt_eq"
  let ax ← collectAxioms ``Peanlib.IntSqrtPort.sqrt_eq
  unless ax.isEmpty do throwError "Axioms in Int.sqrt_eq: {ax}"
  logInfo "exact zero-axiom: Int.sqrt_eq"
