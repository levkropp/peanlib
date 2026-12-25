import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_7e4e7842fd52 : ∀ {n : Nat} (p : Fin n) (i : Fin (n+1)) (h : i.val ≤ p.val), (Peanlib.FinAboveSupport.predAboveClean p i) = (⟨i.val,Nat.lt_of_le_of_lt h p.isLt⟩ : Fin n) := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predAboveClean p i).val (Peanlib.FinAboveSupport.predAboveGraph p i) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_7e4e7842fd52
