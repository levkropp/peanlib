import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_555a71efb5c4 : ∀ {n : Nat} (p i : Fin n) (h : p.val ≤ i.val), (Peanlib.FinAboveSupport.predAboveClean p i.succ) = i := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predAboveClean p i.succ).val (Peanlib.FinAboveSupport.predAboveGraph p i.succ) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_555a71efb5c4
