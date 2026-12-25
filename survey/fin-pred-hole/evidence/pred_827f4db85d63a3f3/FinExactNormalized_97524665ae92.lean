import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_97524665ae92 : ∀ {n : Nat} {p : Fin n} {i : Fin (n+1)} (h : i ≠ p.castSucc), (p.castSucc.succAbove (Peanlib.FinAboveSupport.predAboveClean p i)) = i := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predAboveClean p i).val (p.castSucc.succAbove (Peanlib.FinAboveSupport.predAboveClean p i)).val (Peanlib.FinAboveSupport.predAboveGraph p i) (Peanlib.FinAboveSupport.aboveGraph p.castSucc (Peanlib.FinAboveSupport.predAboveClean p i)) (fun e => h (Fin.eq_of_val_eq e))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_97524665ae92
