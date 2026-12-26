import Replay
import FinTableBase
import FinTableSupport
import ModListScalar
import NatModList
import NatIntervalMod
import Mathlib.Order.Interval.Finset.Nat
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4fa0b4bda43d : ∀ n m:Nat,∀ ⦃x:Nat⦄,x∈List.range' n (n+m-n)→∀ ⦃y:Nat⦄,y∈List.range' n (n+m-n)→x%m=y%m→x=y := by
  intro n m
  have certificate := Replay.exportedNegative
  exact Peanlib.NatIntervalMod.injOn certificate n m
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4fa0b4bda43d
