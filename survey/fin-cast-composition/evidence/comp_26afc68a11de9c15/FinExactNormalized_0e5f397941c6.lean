import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_0e5f397941c6 : ∀ {n : Nat} (p i : Fin (n+1)) (h : p.val < i.val), (p.succAbove (Peanlib.FinAboveSupport.predClean i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h))) = i := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predClean i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)).val (p.succAbove (Peanlib.FinAboveSupport.predClean i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h))).val (Peanlib.FinAboveSupport.predCleanGraph i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)) (Peanlib.FinAboveSupport.aboveGraph p (Peanlib.FinAboveSupport.predClean i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h))) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_0e5f397941c6
