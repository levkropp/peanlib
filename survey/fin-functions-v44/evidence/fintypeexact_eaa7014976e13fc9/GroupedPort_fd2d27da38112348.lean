import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import FinTypeCardExact
import Mathlib.Data.Fintype.Card
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d3de47e16fc5 : ∀ n:Nat,(List.finRange n).length=n := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTypeCardExact.finRangeLength certificate n

theorem exact_313c91fdaf7b : ∀ n:Nat,(List.finRange n).length=n := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTypeCardExact.finRangeLength certificate n

theorem exact_f59ba35b3794 : ∀ {m n:Nat},m≤n→(Peanlib.FinTypeCardExact.prefixSubtype m n).length=m := by
  intro m n h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTypeCardExact.prefixCard certificate m n h

theorem exact_f5b7c78afa51 : type_of% @fin_injective := by
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTypeCardExact.finInjective certificate

theorem exact_08940a46fd85 : type_of% @Fin.val_eq_val_of_heq := by
  intro m n i j h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTypeCardExact.valHeq certificate h

theorem exact_97fdd976ff7a : ∀ {n m:Nat} (h:Fin n=Fin m), cast h=Fin.cast (Peanlib.FinTypeCardExact.finInjective Replay.exportedNegative h) := by
  intro n m h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTypeCardExact.castType certificate h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_d3de47e16fc5
#print axioms Peanlib.FinFunctionExact.exact_313c91fdaf7b
#print axioms Peanlib.FinFunctionExact.exact_f59ba35b3794
#print axioms Peanlib.FinFunctionExact.exact_f5b7c78afa51
#print axioms Peanlib.FinFunctionExact.exact_08940a46fd85
#print axioms Peanlib.FinFunctionExact.exact_97fdd976ff7a
