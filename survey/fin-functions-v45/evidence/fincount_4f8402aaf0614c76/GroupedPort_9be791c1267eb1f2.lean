import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinVectorCount
import Mathlib.Data.Fintype.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_9be791c1267e : ∀ {α:Type u} {n:Nat} [DecidableEq α] (a:α) (v:List.Vector α n), Peanlib.FinCountClean.count (fun i:Fin n=>v.get i=a)=v.toList.count a := by
  intro α n inst a v
  have certificate := Replay.exportedNegative
  exact Peanlib.FinVectorCount.vectorCount certificate a v
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_9be791c1267e
