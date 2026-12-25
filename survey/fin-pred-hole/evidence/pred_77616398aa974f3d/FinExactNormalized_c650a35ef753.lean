import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_c650a35ef753 : ∀ {n : Nat} (p : Fin n), (Peanlib.FinAboveSupport.predAboveClean p p.succ) = p := by
  intro n p
  have certificate := Replay.arithmetic p.val (Peanlib.FinAboveSupport.predAboveClean p p.succ).val (Peanlib.FinAboveSupport.predAboveGraph p p.succ)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_c650a35ef753
