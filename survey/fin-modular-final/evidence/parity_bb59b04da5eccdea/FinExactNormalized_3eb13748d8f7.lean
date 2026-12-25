import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.Parity
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_3eb13748d8f7 : ∀ {n : Nat} (i : Fin (n+1)) (j : Fin n), (∃ k : Nat, (i.succAbove j).val + (Peanlib.FinAboveSupport.predAboveClean j i).val = k+k) ↔ (∃ k : Nat, i.val+j.val = 2*k+1) := by
  intro n i j
  have certificate := Replay.arithmetic i.val j.val (i.succAbove j).val (Peanlib.FinAboveSupport.predAboveClean j i).val (Peanlib.FinAboveSupport.aboveGraph i j) (Peanlib.FinAboveSupport.predAboveGraph j i)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_3eb13748d8f7
