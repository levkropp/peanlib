import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_7ced7e265590 : ∀ {n : Nat} (p i : Fin n), (Peanlib.FinAboveSupport.predAboveClean p (p.castSucc.succAbove i)) = i := by
  intro n p i
  have certificate := Replay.arithmetic p.val i.val (p.castSucc.succAbove i).val (Peanlib.FinAboveSupport.predAboveClean p (p.castSucc.succAbove i)).val (Peanlib.FinAboveSupport.aboveGraph p.castSucc i) (Peanlib.FinAboveSupport.predAboveGraph p (p.castSucc.succAbove i))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_7ced7e265590
