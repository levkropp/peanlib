import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_623d947a515d : ∀ {n : Nat} (p : Fin (n+1)) (hp : p ≠ (⟨0,Nat.zero_lt_succ n⟩ : Fin (n+1))), (Peanlib.FinAboveSupport.predAboveClean (Peanlib.FinAboveSupport.predClean p (Peanlib.FinAboveSupport.predCleanPositive p hp)) p) = (Peanlib.FinAboveSupport.predClean p (Peanlib.FinAboveSupport.predCleanPositive p hp)) := by
  intro n p hp
  have certificate := Replay.arithmetic p.val (Peanlib.FinAboveSupport.predClean p (Peanlib.FinAboveSupport.predCleanPositive p hp)).val (Peanlib.FinAboveSupport.predAboveClean (Peanlib.FinAboveSupport.predClean p (Peanlib.FinAboveSupport.predCleanPositive p hp)) p).val (Peanlib.FinAboveSupport.predCleanGraph p (Peanlib.FinAboveSupport.predCleanPositive p hp)) (Peanlib.FinAboveSupport.predAboveGraph (Peanlib.FinAboveSupport.predClean p (Peanlib.FinAboveSupport.predCleanPositive p hp)) p)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_623d947a515d
