import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import Mathlib.Data.Nat.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7e39c3be4dfd : type_of% @Nat.count_mono_left := by
  intro p inst q inst2 n hpq
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountExtra.compare certificate p q n hpq
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7e39c3be4dfd
