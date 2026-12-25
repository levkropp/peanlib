import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_1b637b32270b : ∀ {n : Nat} (p i : Fin (n+1)) (h : i.val ≤ p.val) (hp : p ≠ Fin.last n), (Peanlib.FinAboveSupport.predAboveClean (p.castPred hp) i) = (⟨i.val,Nat.lt_of_le_of_lt h (p.castPred hp).isLt⟩ : Fin n) := by
  intro n p i h hp
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predAboveClean (p.castPred hp) i).val (Peanlib.FinAboveSupport.predAboveGraph (p.castPred hp) i) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_1b637b32270b
