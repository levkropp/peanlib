import IntRangeSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntRangePort
open Peanlib.IntInterval Peanlib.IntRange
theorem natCast_covBy {a b:Nat} : (Int.ofNat a<Int.ofNat b∧∀ c:Int,Int.ofNat a<c→¬c<Int.ofNat b)↔(a<b∧∀ c:Nat,a<c→¬c<b) :=
  castCovByCF IntIntervalReplay_scope_list_sum_const.exportedNegative
end Peanlib.IntRangePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.natCast_covBy
  let t ← getConstInfo ``Peanlib.IntRangePort.natCast_covBy
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natCast_covBy"
  let ax ← collectAxioms ``Peanlib.IntRangePort.natCast_covBy
  unless ax.isEmpty do throwError "Axioms in Int.natCast_covBy: {ax}"
  logInfo "exact zero-axiom: Int.natCast_covBy"
