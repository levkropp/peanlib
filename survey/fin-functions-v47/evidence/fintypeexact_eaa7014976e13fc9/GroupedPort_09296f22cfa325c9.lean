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
import Mathlib.Order.Interval.Finset.Nat
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5e8f8eafc7c1 : ∀ a b:Nat,(List.range' (a) (b+1-a)).length=b+1-a := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.NatIntervalExact.len certificate (a) (b+1-a)

theorem exact_8f15bedd09cf : ∀ a b:Nat,(List.range' (a) (b-a)).length=b-a := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.NatIntervalExact.len certificate (a) (b-a)

theorem exact_7c352b531205 : ∀ a b:Nat,(List.range' (a+1) (b-a)).length=b-a := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.NatIntervalExact.len certificate (a+1) (b-a)

theorem exact_e2edb2c48803 : ∀ a b:Nat,(List.range' (a+1) (b-a-1)).length=b-a-1 := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.NatIntervalExact.len certificate (a+1) (b-a-1)

theorem exact_308c10a54b9a : ∀ b:Nat,(List.range' (0) (b+1)).length=b+1 := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.NatIntervalExact.len certificate (0) (b+1)

theorem exact_6eb433806b1f : ∀ b:Nat,(List.range' (0) (b)).length=b := by
  intro b
  have certificate := Replay.exportedNegative
  exact Peanlib.NatIntervalExact.len certificate (0) (b)

theorem exact_ab983e194a2e : ∀ a b:Nat,(List.range' (Nat.min a b) (Nat.max a b+1-Nat.min a b)).length=((b:Int)-(a:Int)).natAbs+1 := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.NatIntervalExact.unorderedCard certificate a b
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_5e8f8eafc7c1
#print axioms Peanlib.FinFunctionExact.exact_8f15bedd09cf
#print axioms Peanlib.FinFunctionExact.exact_7c352b531205
#print axioms Peanlib.FinFunctionExact.exact_e2edb2c48803
#print axioms Peanlib.FinFunctionExact.exact_308c10a54b9a
#print axioms Peanlib.FinFunctionExact.exact_6eb433806b1f
#print axioms Peanlib.FinFunctionExact.exact_ab983e194a2e
