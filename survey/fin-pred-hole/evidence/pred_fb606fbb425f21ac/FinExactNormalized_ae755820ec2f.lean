import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_ae755820ec2f : ∀ {n : Nat} {i : Fin (n+2)} (hi : i ≠ Fin.last (n+1)), (Peanlib.FinAboveSupport.predAboveClean (Fin.last n) i) = i.castPred hi := by
  intro n i hi
  have certificate := Replay.arithmetic n i.val (Peanlib.FinAboveSupport.predAboveClean (Fin.last n) i).val (Peanlib.FinAboveSupport.predAboveGraph (Fin.last n) i) i.isLt (fun e => hi (Fin.eq_of_val_eq e))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_ae755820ec2f
