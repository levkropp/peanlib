import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat} {_x1 : Fin _x0} (_x2 : ((Nat.succ _x1.val) < _x0)), (((_x1.val + ((1:Nat) % _x0)) % _x0) = (Nat.succ _x1.val)) := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val ((1:Nat) % (x0)) (((x1.val) + ((1:Nat) % (x0))) % (x0)) (Peanlib.SubgraphSupport.modGraph (1:Nat) (x0)) (Peanlib.SubgraphSupport.modGraph ((x1.val) + ((1:Nat) % (x0))) (x0)) ( x1.isLt ) ( x2 )
  exact ( certificate )

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
