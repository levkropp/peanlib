import GraphSupport
import Arithmetic
import Mathlib.Data.Nat.Bits
namespace Peanlib.FinGraphs
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Nat.div2_bit1 := by
  intro x0
  have certificate := Replay.arithmetic x0 ((((2:Nat) * (x0)) + (1:Nat)) / (2:Nat)) (Peanlib.SubgraphSupport.divGraph (((2:Nat) * (x0)) + (1:Nat)) (2:Nat))
  exact ( certificate )

end Peanlib.FinGraphs
#print axioms Peanlib.FinGraphs.exact_0
