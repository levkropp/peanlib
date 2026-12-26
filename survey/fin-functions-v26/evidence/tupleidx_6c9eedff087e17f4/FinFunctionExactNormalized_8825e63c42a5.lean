import Replay
import FinTableSupport
import FinTupleIndex
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8825e63c42a5 : ∀ {m n:Nat} {γ:Fin (m+n)→Sort u} (v:∀ i,γ i) (i:Fin (m+n)), Peanlib.FinTupleIndex.addCasesCF (fun j=>v (Fin.castAdd n j)) (fun j=>v (Fin.natAdd m j)) i=v i := by
  intro m n γ v i
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleIndex.recompose certificate v i
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_8825e63c42a5
