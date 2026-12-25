import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_107874edbc58 : ∀ {n : Nat} (a : Fin n) (b : Fin (n+1)), (Peanlib.FinAboveSupport.predAboveClean a.castSucc b.castSucc) = (Peanlib.FinAboveSupport.predAboveClean a b).castSucc := by
  intro n a b
  have certificate := Replay.arithmetic a.val b.val (Peanlib.FinAboveSupport.predAboveClean a b).val (Peanlib.FinAboveSupport.predAboveClean a.castSucc b.castSucc).val (Peanlib.FinAboveSupport.predAboveGraph a b) (Peanlib.FinAboveSupport.predAboveGraph a.castSucc b.castSucc)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_107874edbc58
