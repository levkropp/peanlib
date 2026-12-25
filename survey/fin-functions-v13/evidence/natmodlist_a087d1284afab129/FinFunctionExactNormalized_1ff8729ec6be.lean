import Replay
import FinTableSupport
import FinPredicateSupport
import NatModList
import NatModMapList
import Mathlib.Algebra.BigOperators.ModEq
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1ff8729ec6be : ∀ {α:Type u} {n:Nat} {l:List α} {f:α→Nat}, (∀ x∈l,Nat.ModEq n (f x) 0)→Nat.ModEq n (Peanlib.NatModList.sumNat (l.map f)) 0 := by
  intro α n l f h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatModMapList.sumMapZero certificate n l f h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_1ff8729ec6be
