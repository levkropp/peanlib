import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat} {_x1 : Nat} {_x2 : Nat} (_x3 : (_x2 ≤ _x0)) (_x4 : (_x1 < _x2)), ((_x1 % (Nat.succ _x0)) < (_x2 % (Nat.succ _x0))) := by
  intro x0 x1 x2 x3 x4
  have certificate := Replay.arithmetic x0 x1 x2 ((x1) % ((x0) + (1:Nat))) ((x2) % ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (x1) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (x2) ((x0) + (1:Nat))) ( x3 ) ( x4 )
  exact ( certificate )

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
