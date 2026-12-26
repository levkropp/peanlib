import Replay
import FinTableBase
import FinTableSupport
import NatUptoExact
import Mathlib.Data.Nat.Upto
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_bd246a66acaf : type_of% @Nat.Upto.wf := by
  intro p h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatUptoExact.wellFounded certificate h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_bd246a66acaf
