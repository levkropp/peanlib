import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_b8d5fb01138c : type_of% @PNat.XgcdType.isReduced_iff := by
  intro u
  have certificate := Replay.arithmetic u.ap u.bp
  exact Iff.intro (fun h => Subtype.eq (certificate.mp h)) (fun h => certificate.mpr (congrArg Subtype.val h))
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_b8d5fb01138c
