import IntRangeSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntRangePort
open Peanlib.IntInterval Peanlib.IntRange
theorem injOn_natAbs_Iic : ∀ {a:Int},a≤0→∀ {b:Int},b≤0→a.natAbs=b.natAbs→a=b :=
  fun {a} ha {b} hb h=>absInjNonposCF IntIntervalReplay_scope_list_sum_const.exportedNegative ha hb h
end Peanlib.IntRangePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.injOn_natAbs_Iic
  let t ← getConstInfo ``Peanlib.IntRangePort.injOn_natAbs_Iic
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.injOn_natAbs_Iic"
  let ax ← collectAxioms ``Peanlib.IntRangePort.injOn_natAbs_Iic
  unless ax.isEmpty do throwError "Axioms in Int.injOn_natAbs_Iic: {ax}"
  logInfo "exact zero-axiom: Int.injOn_natAbs_Iic"
