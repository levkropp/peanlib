import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d86d4ff51509 : type_of% @Nat.find_add := by
  intro n p inst hm hn h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.addShift certificate p n hm hn h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_d86d4ff51509
