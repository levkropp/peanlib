import IntUnitSupport
import IntSqrtReplay_nat_le_sqrt
import IntSqrtReplay_nat_sqrt_eq
import Lean.Util.CollectAxioms
namespace Peanlib.IntUnitPort
open Peanlib.IntUnit Peanlib.IntSqrt
theorem sq_eq_one_of_sq_le_three {x:Int} (h1:Int.pow x 2≤3) (h2:x≠0) : Int.pow x 2=1 :=
  sqLeThreeCF IntSqrtReplay_nat_le_sqrt.exportedNegative IntSqrtReplay_nat_sqrt_eq.exportedNegative h1 h2
end Peanlib.IntUnitPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.sq_eq_one_of_sq_le_three
  let t ← getConstInfo ``Peanlib.IntUnitPort.sq_eq_one_of_sq_le_three
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.sq_eq_one_of_sq_le_three"
  let ax ← collectAxioms ``Peanlib.IntUnitPort.sq_eq_one_of_sq_le_three
  unless ax.isEmpty do throwError "Axioms in Int.sq_eq_one_of_sq_le_three: {ax}"
  logInfo "exact zero-axiom: Int.sq_eq_one_of_sq_le_three"
