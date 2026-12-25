import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_85e791387ca6 : ∀ {n : Nat} (p : Fin n) (i : Fin (n+1)) (h : i.val < Nat.succ p.val), (Peanlib.FinAboveSupport.predAboveClean p i) = (⟨i.val,Nat.lt_of_le_of_lt (Nat.le_of_lt_succ h) p.isLt⟩ : Fin n) := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predAboveClean p i).val (Peanlib.FinAboveSupport.predAboveGraph p i) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_85e791387ca6
