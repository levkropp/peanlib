import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_92c4095b4d5b : ∀ {n : Nat} (i : Fin (n+1)) (j : Fin n), (Peanlib.FinAboveSupport.predAboveClean (Peanlib.FinAboveSupport.predAboveClean j i) (i.succAbove j)) = j := by
  intro n i j
  have certificate := Replay.arithmetic i.val j.val (Peanlib.FinAboveSupport.predAboveClean j i).val (i.succAbove j).val (Peanlib.FinAboveSupport.predAboveClean (Peanlib.FinAboveSupport.predAboveClean j i) (i.succAbove j)).val (Peanlib.FinAboveSupport.predAboveGraph j i) (Peanlib.FinAboveSupport.aboveGraph i j) (Peanlib.FinAboveSupport.predAboveGraph (Peanlib.FinAboveSupport.predAboveClean j i) (i.succAbove j))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_92c4095b4d5b
