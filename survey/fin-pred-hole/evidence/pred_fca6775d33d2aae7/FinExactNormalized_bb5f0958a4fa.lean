import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_bb5f0958a4fa : ∀ {n : Nat} (p i : Fin (n+1)) (h : p.val < i.val), (Peanlib.FinAboveSupport.predAboveClean (⟨p.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩ : Fin n) i) = (Peanlib.FinAboveSupport.predClean i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)) := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predAboveClean (⟨p.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩ : Fin n) i).val (Peanlib.FinAboveSupport.predClean i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)).val (Peanlib.FinAboveSupport.predAboveGraph (⟨p.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ i.isLt)⟩ : Fin n) i) (Peanlib.FinAboveSupport.predCleanGraph i (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_bb5f0958a4fa
