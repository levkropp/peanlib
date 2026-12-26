import Replay
import FinTableBase
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import FinTupleCons
import FinTuplePartitions
import FinSuccPredExact
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_357974843778 : type_of% @Fin.eq_castSucc_of_ne_last := by
  intro n x h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinSuccPredExact.castSuccOfNe certificate x h

theorem exact_99a2ebb48b61 : type_of% @Fin.forall_fin_succ' := by
  intro n P
  have certificate := Replay.exportedNegative
  exact Peanlib.FinSuccPredExact.forallSucc certificate P

theorem exact_54d4f3b780ed : type_of% @Fin.eq_castSucc_or_eq_last := by
  intro n i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinSuccPredExact.castSuccOrLast certificate i

theorem exact_21a239f02da5 : type_of% @Fin.exists_fin_succ' := by
  intro n P
  have certificate := Replay.exportedNegative
  exact Peanlib.FinSuccPredExact.existsSucc certificate P
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_357974843778
#print axioms Peanlib.FinFunctionExact.exact_99a2ebb48b61
#print axioms Peanlib.FinFunctionExact.exact_54d4f3b780ed
#print axioms Peanlib.FinFunctionExact.exact_21a239f02da5
