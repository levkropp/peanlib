import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_9a824798963e : ∀ {n : Nat} (i : Fin (n+1)) {p q : Fin n} (h : p.val ≤ q.val), (Peanlib.FinAboveSupport.predAboveClean p i).val ≤ (Peanlib.FinAboveSupport.predAboveClean q i).val := by
  intro n i p q h
  have certificate := Replay.arithmetic p.val q.val i.val (Peanlib.FinAboveSupport.predAboveClean p i).val (Peanlib.FinAboveSupport.predAboveClean q i).val (Peanlib.FinAboveSupport.predAboveGraph p i) (Peanlib.FinAboveSupport.predAboveGraph q i) h
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_9a824798963e
