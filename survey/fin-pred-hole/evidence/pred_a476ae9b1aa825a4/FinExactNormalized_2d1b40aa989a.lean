import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_2d1b40aa989a : ∀ {n : Nat} (p i : Fin (n+1)) (h : i.val < p.val), (Peanlib.FinAboveSupport.predAboveClean (Peanlib.FinAboveSupport.predClean p (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h)) i) = (⟨i.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩ : Fin n) := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predClean p (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h)).val (Peanlib.FinAboveSupport.predAboveClean (Peanlib.FinAboveSupport.predClean p (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h)) i).val (Peanlib.FinAboveSupport.predCleanGraph p (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h)) (Peanlib.FinAboveSupport.predAboveGraph (Peanlib.FinAboveSupport.predClean p (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h)) i) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_2d1b40aa989a
