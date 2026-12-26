import Replay
import FinTableSupport
import FinTupleRepeat
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8f9d86eca195 : ∀ {m n:Nat} {α:Sort u} (a:Fin n→α) (k:Fin (m*n)), Peanlib.FinTupleRepeat.repeatCF m a k.rev=Peanlib.FinTupleRepeat.repeatCF m (a∘Fin.rev) k := by
  intro m n α a k
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleRepeat.repeatReverse certificate a k
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_8f9d86eca195
