import GraphSupport
import Arithmetic
import Mathlib.Algebra.Group.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_14db4cc920ec : type_of% @Fin.lt_sub_iff := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val ((x0) - (x2.val)) ((((x0) - (x2.val)) + (x1.val)) % (x0)) ((((x0) - (x2.val)) + (x1.val)) - (x0)) (Peanlib.SubgraphSupport.subGraph (x0) (x2.val)) (Peanlib.SubgraphSupport.modGraph (((x0) - (x2.val)) + (x1.val)) (x0)) (Peanlib.SubgraphSupport.subGraph (((x0) - (x2.val)) + (x1.val)) (x0)) ( x1.isLt ) ( x2.isLt )
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_14db4cc920ec
