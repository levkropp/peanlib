import GraphSupport
import Arithmetic
import Mathlib.Data.Nat.Bits
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat} (_x1 : (¬ (_x0 = (0:Nat)))), ((_x0 / (2:Nat)) < _x0) := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 ((x0) / (2:Nat)) (Peanlib.SubgraphSupport.divGraph (x0) (2:Nat)) (fun h0 => ( x1 ) ( h0 ))
  exact ( certificate )

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
