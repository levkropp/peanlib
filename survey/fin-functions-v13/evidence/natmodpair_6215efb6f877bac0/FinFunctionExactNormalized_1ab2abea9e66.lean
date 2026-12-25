import Replay
import FinTableSupport
import FinPredicateSupport
import NatModList
import NatModMapList
import NatModMapPair
import Mathlib.Algebra.BigOperators.ModEq
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1ab2abea9e66 : ∀ {α:Type u} {n:Nat} {l:List α} {f g:α→Nat}, (∀ x∈l,Nat.ModEq n (f x) (g x))→Nat.ModEq n (Peanlib.NatModList.sumNat (l.map f)) (Peanlib.NatModList.sumNat (l.map g)) := by
  intro α n l f g h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatModMapPair.sumMap certificate n l f g h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_1ab2abea9e66
