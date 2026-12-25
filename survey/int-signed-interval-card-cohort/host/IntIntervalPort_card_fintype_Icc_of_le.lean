import IntIntervalSupport
import IntIntervalReplay_scope_list_sum_const
import Lean.Util.CollectAxioms
namespace Peanlib.IntIntervalPort
open Peanlib.IntInterval
theorem card_fintype_Icc_of_le (a b:Int) (h:a≤b+1) : Int.ofNat (fcardIcc a b)=b+1-a :=
  fcardIccCF IntIntervalReplay_scope_list_sum_const.exportedNegative a b h
end Peanlib.IntIntervalPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.card_fintype_Icc_of_le
  let t ← getConstInfo ``Peanlib.IntIntervalPort.card_fintype_Icc_of_le
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.card_fintype_Icc_of_le"
  let ax ← collectAxioms ``Peanlib.IntIntervalPort.card_fintype_Icc_of_le
  unless ax.isEmpty do throwError "Axioms in Int.card_fintype_Icc_of_le: {ax}"
  logInfo "exact zero-axiom: Int.card_fintype_Icc_of_le"
