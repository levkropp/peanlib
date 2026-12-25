import Replay
import FinTableSupport
import FinPredicateSupport
import NatModList
import NatModMapList
import NatModMapPair
import Mathlib.Algebra.BigOperators.ModEq
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_b5c431ebd9b8 : type_of% @Nat.ModEq.listProd_map := by
  intro α n l f g h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatModMapPair.prodMap certificate n l f g h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_b5c431ebd9b8
