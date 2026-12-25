import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_3ad4c3b4eae9 : type_of% @Fin.one_le_of_ne_zero := by
  intro n k h
  have certificate := Replay.arithmetic n k.val (1%n) (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod n).symm))) (Peanlib.SubgraphSupport.modGraph 1 n)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_3ad4c3b4eae9
