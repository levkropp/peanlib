import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_23edc9bbddb5 : ∀ {n : Nat} (a : Fin n) (b : Fin (n+1)), (Peanlib.FinAboveSupport.predAboveClean a.succ b.succ) = (Peanlib.FinAboveSupport.predAboveClean a b).succ := by
  intro n a b
  have certificate := Replay.arithmetic a.val b.val (Peanlib.FinAboveSupport.predAboveClean a b).val (Peanlib.FinAboveSupport.predAboveClean a.succ b.succ).val (Peanlib.FinAboveSupport.predAboveGraph a b) (Peanlib.FinAboveSupport.predAboveGraph a.succ b.succ)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_23edc9bbddb5
