import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_c81fd357057b : type_of% @Fin.sub_ne_last_of_ne_last_of_le := by
  intro x0 x1 x2 x3 x4 x5
  have certificate := Replay.arithmetic x0 x1.val x2.val (((x0) + (1:Nat)) - (x2.val)) (((((x0) + (1:Nat)) - (x2.val)) + (x1.val)) % ((x0) + (1:Nat))) (((((x0) + (1:Nat)) - (x2.val)) + (x1.val)) - ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((x0) + (1:Nat)) (x2.val)) (Peanlib.SubgraphSupport.modGraph ((((x0) + (1:Nat)) - (x2.val)) + (x1.val)) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((((x0) + (1:Nat)) - (x2.val)) + (x1.val)) ((x0) + (1:Nat))) ( x1.isLt ) ( x2.isLt ) (fun h0 => ( x3 ) (Fin.eq_of_val_eq ( h0 ))) ( x4 ) (by have fin_value_equality := congrArg Fin.val ( x5 ); exact fin_value_equality)
  exact ( certificate )
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_c81fd357057b
