import GraphSupport
import Arithmetic
import Mathlib.Combinatorics.Additive.AP.Three.Defs
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : (0:Nat)=0 := by
  have certificate := Replay.arithmetic 
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
