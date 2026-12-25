import GraphSupport
import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_507e40e4d87b : ∀ {_x0 : Nat} {_x1 : Nat} (_x2 : (_x0 = _x1)) {_x3 : Fin _x0} {_x4 : Fin _x0} (_x5 : (_x3.val < _x4.val)), (_x3.val < _x4.val) := by
  intro x0 x1 x2 x3 x4 x5
  have certificate := Replay.arithmetic x0 x1 x3.val x4.val ( x2 ) ( x3.isLt ) ( x4.isLt ) ( x5 )
  exact ( certificate )
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_507e40e4d87b
