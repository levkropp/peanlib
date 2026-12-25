import GraphSupport
import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_71eb05527c2d : ∀ {_x0 : Nat} {_x1 : Fin _x0} {_x2 : Fin _x0} (_x3 : (_x1.val < _x2.val)), (_x1.val < _x2.val) := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1.val x2.val ( x1.isLt ) ( x2.isLt ) ( x3 )
  exact ( certificate )
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_71eb05527c2d
