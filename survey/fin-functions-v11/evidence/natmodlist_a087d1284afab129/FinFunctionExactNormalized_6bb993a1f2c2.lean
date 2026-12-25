import Replay
import FinTableSupport
import FinPredicateSupport
import NatModList
import Mathlib.Algebra.BigOperators.ModEq
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6bb993a1f2c2 : ∀ {n:Nat} {l:List Nat}, (∀ x∈l, Nat.ModEq n x 0)→Nat.ModEq n (Peanlib.NatModList.sumNat l) 0 := by
  intro n l h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatModList.sumMod certificate n l h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6bb993a1f2c2
