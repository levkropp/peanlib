import Replay
import FinTableBase
import FinTableSupport
import FinTupleIndex
import FinOrderSuccExact
import Mathlib.Data.Fin.SuccPredOrder
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_56840b96f4e0 : ∀ n:Nat, Peanlib.FinOrderSuccExact.succCF (Fin.last n)=Fin.last n := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.FinOrderSuccExact.succLast certificate n

theorem exact_74d589cf5f86 : ∀ {n:Nat} (i:Fin n), Peanlib.FinOrderSuccExact.succCF i.castSucc=i.succ := by
  intro n i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinOrderSuccExact.succCastSucc certificate i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_56840b96f4e0
#print axioms Peanlib.FinFunctionExact.exact_74d589cf5f86
