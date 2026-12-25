import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_21df9e945b19 : ∀ {n : Nat} (p : Fin n) (i : Fin n), ∃ j : Fin (n+1), Peanlib.FinAboveSupport.predAboveClean p j = i := by
  intro n p i
  have certificate := Replay.arithmetic p.val i.val (p.castSucc.succAbove i).val (Peanlib.FinAboveSupport.predAboveClean p (p.castSucc.succAbove i)).val (Peanlib.FinAboveSupport.aboveGraph p.castSucc i) (Peanlib.FinAboveSupport.predAboveGraph p (p.castSucc.succAbove i))
  exact ⟨p.castSucc.succAbove i, Fin.eq_of_val_eq certificate⟩
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_21df9e945b19
