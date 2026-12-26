import Replay
import FinTableBase
import FinTableSupport
import NatDiagExact
import Mathlib.Data.Nat.Init
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_092366afeedc : type_of% @Nat.diag_induction := by
  intro P ha hb hd a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatDiagExact.diagonal certificate P ha hb hd a b h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_092366afeedc
