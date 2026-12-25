import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_b661d8e9f1bb : ∀ {n : Nat} (p : Fin (n+1)) (hp : p ≠ Fin.last n), (Peanlib.FinAboveSupport.predAboveClean (p.castPred hp) p) = (p.castPred hp) := by
  intro n p hp
  have certificate := Replay.arithmetic p.val (Peanlib.FinAboveSupport.predAboveClean (p.castPred hp) p).val (Peanlib.FinAboveSupport.predAboveGraph (p.castPred hp) p)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_b661d8e9f1bb
