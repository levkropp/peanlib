import Replay
import FinTableBase
import FinTableSupport
import NatLeRecExact
import NatLeRecMapExact
import Mathlib.Data.Nat.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_02847d25a983 : type_of% @Nat.leRecOn_injective := by
  intro C n m hnm next hn
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecMapExact.injective certificate hnm (@next) hn

theorem exact_668693716f82 : type_of% @Nat.leRecOn_surjective := by
  intro C n m hnm next hn
  have certificate := Replay.exportedNegative
  exact Peanlib.NatLeRecMapExact.surjective certificate hnm (@next) hn
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_02847d25a983
#print axioms Peanlib.FinFunctionExact.exact_668693716f82
