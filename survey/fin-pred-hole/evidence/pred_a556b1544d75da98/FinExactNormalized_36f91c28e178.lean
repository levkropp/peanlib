import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_36f91c28e178 : ∀ {n : Nat} (p i : Fin n) (h : i.val < p.val), (Peanlib.FinAboveSupport.predAboveClean p i.succ) = (⟨Nat.succ i.val,Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) p.isLt⟩ : Fin n) := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predAboveClean p i.succ).val (Peanlib.FinAboveSupport.predAboveGraph p i.succ) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_36f91c28e178
