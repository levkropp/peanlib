import Replay
import FinTableSupport
import FinPredicateSupport
import NatModList
import NatModMapList
import Mathlib.Algebra.BigOperators.ModEq
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2d29279cf6c3 : type_of% @Nat.ModEq.listProd_map_one := by
  intro α n l f h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatModMapList.prodMapOne certificate n l f h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2d29279cf6c3
