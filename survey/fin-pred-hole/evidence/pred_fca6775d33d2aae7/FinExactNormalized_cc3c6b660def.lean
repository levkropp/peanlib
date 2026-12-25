import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_cc3c6b660def : ∀ {n : Nat} (p i : Fin n) (h : p.val < i.val), (Peanlib.FinAboveSupport.predAboveClean p i.castSucc) = (Peanlib.FinAboveSupport.predClean i.castSucc (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)) := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predAboveClean p i.castSucc).val (Peanlib.FinAboveSupport.predClean i.castSucc (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)).val (Peanlib.FinAboveSupport.predAboveGraph p i.castSucc) (Peanlib.FinAboveSupport.predCleanGraph i.castSucc (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_cc3c6b660def
