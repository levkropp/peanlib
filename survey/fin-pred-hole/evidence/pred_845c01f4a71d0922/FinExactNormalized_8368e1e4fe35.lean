import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_8368e1e4fe35 : ∀ {n : Nat} {p q : Fin n} (h : p.val ≤ q.val) {i j : Fin (n+1)} (hij : i.val ≤ j.val), (Peanlib.FinAboveSupport.predAboveClean p i).val ≤ (Peanlib.FinAboveSupport.predAboveClean q j).val := by
  intro n p q h i j hij
  have certificate := Replay.arithmetic p.val q.val i.val j.val (Peanlib.FinAboveSupport.predAboveClean p i).val (Peanlib.FinAboveSupport.predAboveClean q j).val (Peanlib.FinAboveSupport.predAboveGraph p i) (Peanlib.FinAboveSupport.predAboveGraph q j) h hij
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_8368e1e4fe35
