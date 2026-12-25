import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGcdRaw
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.val_add_one_of_lt' := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val ((1:Nat) % (x0)) (((x1.val) + ((1:Nat) % (x0))) % (x0)) (Peanlib.SubgraphSupport.modGraph (1:Nat) (x0)) (Peanlib.SubgraphSupport.modGraph ((x1.val) + ((1:Nat) % (x0))) (x0)) ( x1.isLt ) ( x2 )
  exact ( certificate )
end Peanlib.FinGcdRaw
#print axioms Peanlib.FinGcdRaw.exact_0
