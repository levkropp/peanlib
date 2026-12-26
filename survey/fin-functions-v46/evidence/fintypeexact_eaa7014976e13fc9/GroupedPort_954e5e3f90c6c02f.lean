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
import Mathlib.Order.Interval.Finset.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a828e5a094c4 : ∀ {n:Nat} (a b:Fin n), (Peanlib.FinIntervalCard.icc a b).length=b.val+1-a.val := by
  intro n a b
  have certificate := Replay.exportedNegative
  exact Peanlib.FinIntervalCard.iccCard certificate a b

theorem exact_bc6feaecf44a : ∀ {n:Nat} (a b:Fin n), (Peanlib.FinIntervalCard.ico a b).length=b.val-a.val := by
  intro n a b
  have certificate := Replay.exportedNegative
  exact Peanlib.FinIntervalCard.icoCard certificate a b

theorem exact_39261a846871 : ∀ {n:Nat} (a b:Fin n), (Peanlib.FinIntervalCard.ioc a b).length=b.val-a.val := by
  intro n a b
  have certificate := Replay.exportedNegative
  exact Peanlib.FinIntervalCard.iocCard certificate a b

theorem exact_6da120308448 : ∀ {n:Nat} (a b:Fin n), (Peanlib.FinIntervalCard.ioo a b).length=b.val-a.val-1 := by
  intro n a b
  have certificate := Replay.exportedNegative
  exact Peanlib.FinIntervalCard.iooCard certificate a b

theorem exact_028cd74c18f5 : ∀ {n:Nat} (a b:Fin n), (Peanlib.FinIntervalCard.unordered a b).length=((b.val:Int)-(a.val:Int)).natAbs+1 := by
  intro n a b
  have certificate := Replay.exportedNegative
  exact Peanlib.FinIntervalCard.unorderedCard certificate a b
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_a828e5a094c4
#print axioms Peanlib.FinFunctionExact.exact_bc6feaecf44a
#print axioms Peanlib.FinFunctionExact.exact_39261a846871
#print axioms Peanlib.FinFunctionExact.exact_6da120308448
#print axioms Peanlib.FinFunctionExact.exact_028cd74c18f5
