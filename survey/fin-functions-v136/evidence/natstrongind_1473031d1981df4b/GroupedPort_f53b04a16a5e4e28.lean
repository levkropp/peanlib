import Replay
import FinTableBase
import FinTableSupport
import NatStrongIndExact
import Mathlib.Data.Nat.Init
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_57b93a99dc2e : type_of% @Nat.strong_induction_on := by
  intro p n h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatStrongIndExact.strong certificate n h

theorem exact_5640ec2ca281 : type_of% @Nat.case_strong_induction_on := by
  intro p a hz hi
  have certificate := Replay.exportedNegative
  exact Peanlib.NatStrongIndExact.caseStrong certificate a hz hi
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_57b93a99dc2e
#print axioms Peanlib.FinFunctionExact.exact_5640ec2ca281
