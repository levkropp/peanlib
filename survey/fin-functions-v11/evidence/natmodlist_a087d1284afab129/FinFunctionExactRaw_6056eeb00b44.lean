import Replay
import FinTableSupport
import FinPredicateSupport
import NatModList
import Mathlib.Algebra.BigOperators.ModEq
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6056eeb00b44 : type_of% @Nat.ModEq.listProd_one := by
  intro n l h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatModList.prodMod certificate n l h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6056eeb00b44
