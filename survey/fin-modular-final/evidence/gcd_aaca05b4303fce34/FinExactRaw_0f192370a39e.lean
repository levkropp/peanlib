import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_0f192370a39e : type_of% @Fin.val_sub_lt_of_lt_of_le := by
  intro x0 x1 x2 x3 x4 x5
  have certificate := Replay.arithmetic x0 x1 x2.val x3.val ((x0) - (x3.val)) ((((x0) - (x3.val)) + (x2.val)) % (x0)) ((((x0) - (x3.val)) + (x2.val)) - (x0)) (Peanlib.SubgraphSupport.subGraph (x0) (x3.val)) (Peanlib.SubgraphSupport.modGraph (((x0) - (x3.val)) + (x2.val)) (x0)) (Peanlib.SubgraphSupport.subGraph (((x0) - (x3.val)) + (x2.val)) (x0)) ( x2.isLt ) ( x3.isLt ) ( x4 ) ( x5 )
  exact ( certificate )
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_0f192370a39e
