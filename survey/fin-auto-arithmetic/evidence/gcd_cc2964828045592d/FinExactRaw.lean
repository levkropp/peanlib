import GraphSupport
import Arithmetic
import Mathlib.Data.Nat.Bits
namespace Peanlib.FinGcdRaw
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Nat.binaryRec_decreasing := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 ((x0) / (2:Nat)) (Peanlib.SubgraphSupport.divGraph (x0) (2:Nat)) (fun h0 => ( x1 ) ( h0 ))
  exact ( certificate )
end Peanlib.FinGcdRaw
#print axioms Peanlib.FinGcdRaw.exact_0
