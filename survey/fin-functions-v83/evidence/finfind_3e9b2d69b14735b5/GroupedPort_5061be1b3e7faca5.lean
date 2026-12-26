import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import ListFirstShape
import TakeWhileExact
import RightWhileExact
import Mathlib.Data.List.DropRight
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_9a7d5450dc3a : type_of% @List.rdropWhile_eq_nil_iff := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.RightWhileExact.rdropNil certificate p l

theorem exact_9e56488bc1ba : type_of% @List.rtakeWhile_eq_self_iff := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.RightWhileExact.rtakeSelf certificate p l

theorem exact_e00be11fb575 : type_of% @List.rtakeWhile_idempotent := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.RightWhileExact.rtakeIdem certificate p l

theorem exact_8da72fe95ee7 : type_of% @List.dropWhile_idempotent := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.RightWhileExact.dropIdem certificate p l

theorem exact_0adf18b247a2 : type_of% @List.rdropWhile_idempotent := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.RightWhileExact.rdropIdem certificate p l

theorem exact_25c0645d0485 : type_of% @List.rdropWhile_last_not := by
  intro α p l hl
  have certificate := Replay.exportedNegative
  exact Peanlib.RightWhileExact.rdropLast certificate p l hl

theorem exact_39f4d12df629 : type_of% @List.rdropWhile_eq_self_iff := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.RightWhileExact.rdropSelf certificate p l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_9a7d5450dc3a
#print axioms Peanlib.FinFunctionExact.exact_9e56488bc1ba
#print axioms Peanlib.FinFunctionExact.exact_e00be11fb575
#print axioms Peanlib.FinFunctionExact.exact_8da72fe95ee7
#print axioms Peanlib.FinFunctionExact.exact_0adf18b247a2
#print axioms Peanlib.FinFunctionExact.exact_25c0645d0485
#print axioms Peanlib.FinFunctionExact.exact_39f4d12df629
