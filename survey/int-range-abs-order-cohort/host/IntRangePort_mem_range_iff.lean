import IntRangeSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntRangePort
open Peanlib.IntInterval Peanlib.IntRange
theorem mem_range_iff {m n r:Int} : r∈intervalList m (n-m).toNat↔m≤r∧r<n :=
  memRangeSignedCF IntIntervalReplay_scope_list_sum_const.exportedNegative
end Peanlib.IntRangePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mem_range_iff
  let t ← getConstInfo ``Peanlib.IntRangePort.mem_range_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.mem_range_iff"
  let ax ← collectAxioms ``Peanlib.IntRangePort.mem_range_iff
  unless ax.isEmpty do throwError "Axioms in Int.mem_range_iff: {ax}"
  logInfo "exact zero-axiom: Int.mem_range_iff"
