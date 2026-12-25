import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_84df98790b43 : type_of% @Fin.sub_val_lt_sub := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1.val x2.val ((x0) - (x1.val)) ((((x0) - (x1.val)) + (x2.val)) % (x0)) ((((x0) - (x1.val)) + (x2.val)) - (x0)) (Peanlib.SubgraphSupport.subGraph (x0) (x1.val)) (Peanlib.SubgraphSupport.modGraph (((x0) - (x1.val)) + (x2.val)) (x0)) (Peanlib.SubgraphSupport.subGraph (((x0) - (x1.val)) + (x2.val)) (x0)) ( x1.isLt ) ( x2.isLt ) ( x3 )
  exact ( certificate )
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_84df98790b43
