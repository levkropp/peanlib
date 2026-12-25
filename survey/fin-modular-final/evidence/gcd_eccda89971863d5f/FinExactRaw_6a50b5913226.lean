import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_6a50b5913226 : type_of% @Fin.last_sub := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val (((x0) + (1:Nat)) - (x1.val)) (((((x0) + (1:Nat)) - (x1.val)) + (x0)) % ((x0) + (1:Nat))) (((x0) + (1:Nat)) - ((x1.val) + (1:Nat))) (((((x0) + (1:Nat)) - (x1.val)) + (x0)) - ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((x0) + (1:Nat)) (x1.val)) (Peanlib.SubgraphSupport.modGraph ((((x0) + (1:Nat)) - (x1.val)) + (x0)) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((x0) + (1:Nat)) ((x1.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((((x0) + (1:Nat)) - (x1.val)) + (x0)) ((x0) + (1:Nat))) ( x1.isLt )
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_6a50b5913226
