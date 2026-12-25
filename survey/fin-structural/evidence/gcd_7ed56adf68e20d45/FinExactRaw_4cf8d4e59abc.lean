import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_4cf8d4e59abc : type_of% @Fin.rev_injective := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1.val x2.val ((x0) - ((x1.val) + (1:Nat))) ((x0) - ((x2.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) ((x1.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) ((x2.val) + (1:Nat))) ( x1.isLt ) ( x2.isLt ) (by have fin_value_equality := congrArg Fin.val ( x3 ); exact fin_value_equality)
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_4cf8d4e59abc
