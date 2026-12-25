import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_78c27e283ec7 : ∀ {n : Nat} (p : Fin n) {i j : Fin (n+1)} (h : i.val ≤ j.val), (Peanlib.FinAboveSupport.predAboveClean p i).val ≤ (Peanlib.FinAboveSupport.predAboveClean p j).val := by
  intro n p i j h
  have certificate := Replay.arithmetic p.val i.val j.val (Peanlib.FinAboveSupport.predAboveClean p i).val (Peanlib.FinAboveSupport.predAboveClean p j).val (Peanlib.FinAboveSupport.predAboveGraph p i) (Peanlib.FinAboveSupport.predAboveGraph p j) h
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_78c27e283ec7
