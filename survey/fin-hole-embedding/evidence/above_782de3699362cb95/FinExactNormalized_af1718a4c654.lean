import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_af1718a4c654 : ∀ {n : Nat} (p : Fin (n+1)) {i j : Fin n}, i.val < j.val → (p.succAbove i).val < (p.succAbove j).val := by
  intro n p i j h
  have certificate := Replay.arithmetic p.val i.val j.val (p.succAbove i).val (p.succAbove j).val (Peanlib.FinAboveSupport.aboveGraph p i) (Peanlib.FinAboveSupport.aboveGraph p j) h
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_af1718a4c654
