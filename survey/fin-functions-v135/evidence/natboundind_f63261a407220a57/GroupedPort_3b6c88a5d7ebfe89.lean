import Replay
import FinTableBase
import FinTableSupport
import FinXorNumGraph
import NatBoundedIndExact
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_95e45c096994 : type_of% @Nat.le_induction := by
  intro m P base succ n hmn
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBoundedIndExact.leInd certificate base succ n hmn

theorem exact_43754db3e590 : type_of% @Nat.set_induction_bounded := by
  intro n k S hk step h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBoundedIndExact.setBounded certificate hk step h

theorem exact_f91b6784ccad : type_of% @Nat.set_induction := by
  intro S h0 step n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatBoundedIndExact.setAll certificate h0 step n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_95e45c096994
#print axioms Peanlib.FinFunctionExact.exact_43754db3e590
#print axioms Peanlib.FinFunctionExact.exact_f91b6784ccad
