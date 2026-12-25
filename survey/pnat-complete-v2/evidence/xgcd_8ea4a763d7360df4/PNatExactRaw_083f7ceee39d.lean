import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_083f7ceee39d : type_of% @PNat.XgcdType.start_v := by
  intro a b
  have certificate := Replay.arithmetic a.val b.val (a.val-1) (b.val-1) ((Peanlib.SubgraphSupport.subGraph a.val 1).1 a.2) ((Peanlib.SubgraphSupport.subGraph b.val 1).1 b.2)
  exact Prod.ext certificate.1 certificate.2
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_083f7ceee39d
