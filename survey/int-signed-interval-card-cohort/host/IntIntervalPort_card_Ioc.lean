import IntIntervalSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntIntervalPort
open Peanlib.IntInterval
theorem card_Ioc (a b:Int) : cardIoc a b=(b-a).toNat :=
  cardIocCF IntIntervalReplay_scope_list_sum_const.exportedNegative a b
end Peanlib.IntIntervalPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.card_Ioc
  let t ← getConstInfo ``Peanlib.IntIntervalPort.card_Ioc
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.card_Ioc"
  let ax ← collectAxioms ``Peanlib.IntIntervalPort.card_Ioc
  unless ax.isEmpty do throwError "Axioms in Int.card_Ioc: {ax}"
  logInfo "exact zero-axiom: Int.card_Ioc"
