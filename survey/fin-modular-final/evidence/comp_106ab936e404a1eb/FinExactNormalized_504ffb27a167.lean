import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_504ffb27a167 : ∀ {n : Nat} (i : Fin (n+1)) (j : Fin n), ((i.succAbove j).succAbove (Peanlib.FinAboveSupport.predAboveClean j i)) = i := by
  intro n i j
  have certificate := Replay.arithmetic i.val j.val (Peanlib.FinAboveSupport.predAboveClean j i).val (i.succAbove j).val ((i.succAbove j).succAbove (Peanlib.FinAboveSupport.predAboveClean j i)).val (Peanlib.FinAboveSupport.predAboveGraph j i) (Peanlib.FinAboveSupport.aboveGraph i j) (Peanlib.FinAboveSupport.aboveGraph (i.succAbove j) (Peanlib.FinAboveSupport.predAboveClean j i))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_504ffb27a167
