import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_cc012f0342b0 : ∀ {n : Nat} (p i : Fin n) (h : i.val ≤ p.val), (Peanlib.FinAboveSupport.predAboveClean p i.castSucc) = i := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predAboveClean p i.castSucc).val (Peanlib.FinAboveSupport.predAboveGraph p i.castSucc) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_cc012f0342b0
