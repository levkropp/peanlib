import GraphSupport
import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_7b436d48644f : ∀ {_x0 : Nat} (_x1 : Nat) {_x2 : Fin _x0} {_x3 : Fin _x0} (_x4 : (_x2.val < _x3.val)), ((_x1 + _x2.val) < (_x1 + _x3.val)) := by
  intro x0 x1 x2 x3 x4
  have certificate := Replay.arithmetic x0 x1 x2.val x3.val ( x2.isLt ) ( x3.isLt ) ( x4 )
  exact ( certificate )
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_7b436d48644f
