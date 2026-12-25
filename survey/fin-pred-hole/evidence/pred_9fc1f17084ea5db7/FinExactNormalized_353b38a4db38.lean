import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_353b38a4db38 : ∀ {n : Nat} {p : Fin (n+1)}, (Peanlib.FinAboveSupport.predAboveClean p (Fin.last (n+1))) = Fin.last n := by
  intro n p
  have certificate := Replay.arithmetic n p.val (Peanlib.FinAboveSupport.predAboveClean p (Fin.last (n+1))).val (Peanlib.FinAboveSupport.predAboveGraph p (Fin.last (n+1))) p.isLt
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_353b38a4db38
