import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_6c865d2a02ad : ∀ {n : Nat} {i : Fin (n+1)}, (Peanlib.FinAboveSupport.predAboveClean (Fin.last n) i.castSucc) = i := by
  intro n i
  have certificate := Replay.arithmetic n i.val (Peanlib.FinAboveSupport.predAboveClean (Fin.last n) i.castSucc).val (Peanlib.FinAboveSupport.predAboveGraph (Fin.last n) i.castSucc) i.isLt
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_6c865d2a02ad
