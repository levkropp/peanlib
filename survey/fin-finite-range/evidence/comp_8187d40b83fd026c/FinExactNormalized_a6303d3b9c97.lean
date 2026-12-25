import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_a6303d3b9c97 : ∀ {n : Nat} (i : Fin (n+2)) (j : Fin (n+1)) (k : Fin n), ((i.succAbove j).succAbove ((Peanlib.FinAboveSupport.predAboveClean j i).succAbove k)) = (i.succAbove (j.succAbove k)) := by
  intro n i j k
  have certificate := Replay.arithmetic i.val j.val k.val (i.succAbove j).val (Peanlib.FinAboveSupport.predAboveClean j i).val ((Peanlib.FinAboveSupport.predAboveClean j i).succAbove k).val ((i.succAbove j).succAbove ((Peanlib.FinAboveSupport.predAboveClean j i).succAbove k)).val (j.succAbove k).val (i.succAbove (j.succAbove k)).val (Peanlib.FinAboveSupport.aboveGraph i j) (Peanlib.FinAboveSupport.predAboveGraph j i) (Peanlib.FinAboveSupport.aboveGraph (Peanlib.FinAboveSupport.predAboveClean j i) k) (Peanlib.FinAboveSupport.aboveGraph (i.succAbove j) ((Peanlib.FinAboveSupport.predAboveClean j i).succAbove k)) (Peanlib.FinAboveSupport.aboveGraph j k) (Peanlib.FinAboveSupport.aboveGraph i (j.succAbove k))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_a6303d3b9c97
