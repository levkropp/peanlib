import IntRangeSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntRangePort
open Peanlib.IntInterval Peanlib.IntRange
theorem strictAntiOn_natAbs : ∀ {a:Int},a≤0→∀ {b:Int},b≤0→a<b→b.natAbs<a.natAbs :=
  fun {a} ha {b} hb hab=>absStrictAntiCF IntIntervalReplay_scope_list_sum_const.exportedNegative ha hb hab
end Peanlib.IntRangePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.strictAntiOn_natAbs
  let t ← getConstInfo ``Peanlib.IntRangePort.strictAntiOn_natAbs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.strictAntiOn_natAbs"
  let ax ← collectAxioms ``Peanlib.IntRangePort.strictAntiOn_natAbs
  unless ax.isEmpty do throwError "Axioms in Int.strictAntiOn_natAbs: {ax}"
  logInfo "exact zero-axiom: Int.strictAntiOn_natAbs"
