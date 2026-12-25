import IntIntervalSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntIntervalPort
open Peanlib.IntInterval
theorem card_fintype_Ioo_of_lt (a b:Int) (h:a<b) : Int.ofNat (fcardIoo a b)=b-a-1 :=
  fcardIooCF IntIntervalReplay_scope_list_sum_const.exportedNegative a b h
end Peanlib.IntIntervalPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.card_fintype_Ioo_of_lt
  let t ← getConstInfo ``Peanlib.IntIntervalPort.card_fintype_Ioo_of_lt
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.card_fintype_Ioo_of_lt"
  let ax ← collectAxioms ``Peanlib.IntIntervalPort.card_fintype_Ioo_of_lt
  unless ax.isEmpty do throwError "Axioms in Int.card_fintype_Ioo_of_lt: {ax}"
  logInfo "exact zero-axiom: Int.card_fintype_Ioo_of_lt"
