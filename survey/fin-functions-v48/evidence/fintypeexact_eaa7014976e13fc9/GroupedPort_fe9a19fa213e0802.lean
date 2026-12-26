import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import ListIcoLength
import FinTypeCardExact
import FinIntervalCard
import NatIntervalExact
import NatIntervalSingleton
import Mathlib.Order.Interval.Finset.Nat
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f52c85d2485e : ∀ {a b:Nat},a∈Peanlib.NatIntervalSingleton.interval b↔a=b+1 := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.NatIntervalSingleton.memEq certificate a b

theorem exact_39f01cad5fe7 : ∀ {b:Nat} (a:Peanlib.NatIntervalSingleton.intervalSubtype b),a=⟨b+1,(Peanlib.NatIntervalSingleton.memEq Replay.exportedNegative (b+1) b).mpr rfl⟩ := by
  intro b a
  have certificate := Replay.exportedNegative
  exact Peanlib.NatIntervalSingleton.uniqueSubtype certificate b a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f52c85d2485e
#print axioms Peanlib.FinFunctionExact.exact_39f01cad5fe7
