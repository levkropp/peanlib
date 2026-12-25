import IntSqrtSupport
import IntSqrtReplay_nat_sqrt_eq
import Lean.Util.CollectAxioms
namespace Peanlib.IntSqrtPort
open Peanlib.IntSqrt Peanlib.ENatPowCompare
theorem exists_mul_self (x:Int) : (∃ n:Int,n*n=x)↔iRoot x*iRoot x=x :=
  iRootExistsSquareCF IntSqrtReplay_nat_sqrt_eq.exportedNegative x
end Peanlib.IntSqrtPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.exists_mul_self
  let t ← getConstInfo ``Peanlib.IntSqrtPort.exists_mul_self
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.exists_mul_self"
  let ax ← collectAxioms ``Peanlib.IntSqrtPort.exists_mul_self
  unless ax.isEmpty do throwError "Axioms in Int.exists_mul_self: {ax}"
  logInfo "exact zero-axiom: Int.exists_mul_self"
