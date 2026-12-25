import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_025e2fa143f9 : ∀ {n : Nat} (p i : Fin (n+1)) (h : p.val ≤ i.val) (hp : p ≠ (⟨0,Nat.zero_lt_succ n⟩ : Fin (n+1))), (Peanlib.FinAboveSupport.predAboveClean (Peanlib.FinAboveSupport.predClean p (Peanlib.FinAboveSupport.predCleanPositive p hp)) i) = (Peanlib.FinAboveSupport.predClean i (Nat.lt_of_lt_of_le (Peanlib.FinAboveSupport.predCleanPositive p hp) h)) := by
  intro n p i h hp
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predClean p (Peanlib.FinAboveSupport.predCleanPositive p hp)).val (Peanlib.FinAboveSupport.predAboveClean (Peanlib.FinAboveSupport.predClean p (Peanlib.FinAboveSupport.predCleanPositive p hp)) i).val (Peanlib.FinAboveSupport.predClean i (Nat.lt_of_lt_of_le (Peanlib.FinAboveSupport.predCleanPositive p hp) h)).val (Peanlib.FinAboveSupport.predCleanGraph p (Peanlib.FinAboveSupport.predCleanPositive p hp)) (Peanlib.FinAboveSupport.predAboveGraph (Peanlib.FinAboveSupport.predClean p (Peanlib.FinAboveSupport.predCleanPositive p hp)) i) (Peanlib.FinAboveSupport.predCleanGraph i (Nat.lt_of_lt_of_le (Peanlib.FinAboveSupport.predCleanPositive p hp) h)) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_025e2fa143f9
