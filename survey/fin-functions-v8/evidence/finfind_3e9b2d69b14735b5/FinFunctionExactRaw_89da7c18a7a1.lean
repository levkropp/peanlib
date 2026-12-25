import Replay
import FinTableSupport
import FinPredicateSupport
import NatFindPA
import Mathlib.Data.Nat.Find
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_89da7c18a7a1 : type_of% @Nat.find_congr' := by
  intro p q inst inst2 hp hq h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatFindPA.congrAll certificate p q hp hq h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_89da7c18a7a1
