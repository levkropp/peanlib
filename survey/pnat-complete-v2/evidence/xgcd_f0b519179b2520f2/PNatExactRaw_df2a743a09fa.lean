import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_df2a743a09fa : type_of% @PNat.XgcdType.flip_z := by
  intro u
  have certificate := Replay.arithmetic u.wp
  exact Subtype.eq certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_df2a743a09fa
