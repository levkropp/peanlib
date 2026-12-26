import Replay
import FinTableSupport
import ListIcoBag
import Mathlib.Data.List.Intervals
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_56dc5a8e8131 : ∀ n m l:Nat, @Peanlib.ListBagClean.bagCF Nat instBEqOfDecidableEq (List.Ico n m) (List.Ico m l)=[] := by
  intro n m l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListIcoBag.bagConsecutive certificate n m l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_56dc5a8e8131
