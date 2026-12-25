import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_6fac346a0e51 : ∀ {n : Nat} (p : Fin n) (i : Fin (n+1)) (h : Nat.succ p.val ≤ i.val), (Peanlib.FinAboveSupport.predAboveClean p i) = (Peanlib.FinAboveSupport.predClean i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)) := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predAboveClean p i).val (Peanlib.FinAboveSupport.predClean i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)).val (Peanlib.FinAboveSupport.predAboveGraph p i) (Peanlib.FinAboveSupport.predCleanGraph i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_6fac346a0e51
