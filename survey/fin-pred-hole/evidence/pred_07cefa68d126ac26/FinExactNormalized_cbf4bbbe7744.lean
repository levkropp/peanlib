import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_cbf4bbbe7744 : ∀ {n : Nat} (p : Fin n), (Peanlib.FinAboveSupport.predAboveClean p p.castSucc) = p := by
  intro n p
  have certificate := Replay.arithmetic p.val (Peanlib.FinAboveSupport.predAboveClean p p.castSucc).val (Peanlib.FinAboveSupport.predAboveGraph p p.castSucc)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_cbf4bbbe7744
