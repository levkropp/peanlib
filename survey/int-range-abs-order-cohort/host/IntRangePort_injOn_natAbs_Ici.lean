import IntRangeSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntRangePort
open Peanlib.IntInterval Peanlib.IntRange
theorem injOn_natAbs_Ici : ∀ {a:Int},0≤a→∀ {b:Int},0≤b→a.natAbs=b.natAbs→a=b :=
  fun {a} ha {b} hb h=>absInjNonnegCF IntIntervalReplay_scope_list_sum_const.exportedNegative ha hb h
end Peanlib.IntRangePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.injOn_natAbs_Ici
  let t ← getConstInfo ``Peanlib.IntRangePort.injOn_natAbs_Ici
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.injOn_natAbs_Ici"
  let ax ← collectAxioms ``Peanlib.IntRangePort.injOn_natAbs_Ici
  unless ax.isEmpty do throwError "Axioms in Int.injOn_natAbs_Ici: {ax}"
  logInfo "exact zero-axiom: Int.injOn_natAbs_Ici"
