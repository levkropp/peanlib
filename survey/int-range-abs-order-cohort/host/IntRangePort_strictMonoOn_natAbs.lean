import IntRangeSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntRangePort
open Peanlib.IntInterval Peanlib.IntRange
theorem strictMonoOn_natAbs : ∀ {a:Int},0≤a→∀ {b:Int},0≤b→a<b→a.natAbs<b.natAbs :=
  fun {a} ha {b} hb hab=>absStrictMonoCF IntIntervalReplay_scope_list_sum_const.exportedNegative ha hb hab
end Peanlib.IntRangePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.strictMonoOn_natAbs
  let t ← getConstInfo ``Peanlib.IntRangePort.strictMonoOn_natAbs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.strictMonoOn_natAbs"
  let ax ← collectAxioms ``Peanlib.IntRangePort.strictMonoOn_natAbs
  unless ax.isEmpty do throwError "Axioms in Int.strictMonoOn_natAbs: {ax}"
  logInfo "exact zero-axiom: Int.strictMonoOn_natAbs"
