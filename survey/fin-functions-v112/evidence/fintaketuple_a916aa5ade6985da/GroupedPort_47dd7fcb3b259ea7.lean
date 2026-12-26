import Replay
import FinTableBase
import FinTableSupport
import FinTupleTakeExact
import Mathlib.Data.Fin.Tuple.Take
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_cc0f3b8bbcfa : type_of% @Fin.ofFn_take_eq_take_ofFn := by
  intro n α m h v
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleTakeExact.takeOfFn certificate m n h v

theorem exact_cdc93937d089 : type_of% @Fin.ofFn_take_get := by
  intro α m l h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleTakeExact.takeGet certificate m l h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_cc0f3b8bbcfa
#print axioms Peanlib.FinFunctionExact.exact_cdc93937d089
