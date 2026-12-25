import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_87d59cea4049 : ∀ {n : Nat} [inst : NeZero n] (p : Fin (n+1)) (i : Fin n), 0%n<i.val → 0%(n+1)<(p.succAbove i).val := by
  intro n inst p i h
  have certificate := Replay.arithmetic p.val i.val (p.succAbove i).val (Peanlib.FinAboveSupport.aboveGraph p i) ((Nat.zero_mod n) ▸ (show 0%n<i.val from h))
  exact show 0%(n+1)<(p.succAbove i).val from (Nat.zero_mod (n+1)).symm ▸ certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_87d59cea4049
